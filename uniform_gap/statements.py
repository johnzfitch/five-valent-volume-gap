"""Write statements.md and the leanlinks.tex of each paper from statements.toml, the papers and the Lean files.

    python statements.py            write the files
    python statements.py --check    write nothing, fail if a file is out of date
    python statements.py --lean DIR look up the names of the unpublished libraries in DIR

statements.toml says for every theorem, proposition, lemma and corollary of the
current papers what is proved in Lean. The numbers and titles are not in it. This
program reads them from the LaTeX sources. It stops if a statement has no entry, if an
entry has no statement, or if a Lean name of a published library does not exist.

leanlinks.tex has the marks in the margin of a paper and the table at its end. Their links
lead to the lines of one commit, `commit` in statements.toml. To move them to a later
state of lean/, change that value, run this program and build the papers again.

To publish a library, add it to lean/ and set `published = true` in statements.toml.
Needs Python 3.11 or later and nothing else.
"""
import io
import re
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
WEB = "https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/"
KINDS = {"theorem": "Theorem", "proposition": "Proposition", "lemma": "Lemma", "corollary": "Corollary",
         "boxedlemma": "Lemma", "boxedcorollary": "Corollary"}
PREFIX = {"theorem": "thm", "proposition": "prop", "boxedlemma": "blem", "boxedcorollary": "bcor"}
STATUS = {"proved": "proved", "part": "in part", "bypassed": "another way", "open": "not in Lean"}


def source(path):
    """The LaTeX source without comments and with its \\input files."""
    text = re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf-8"))

    def insert(m):
        p = path.parent / m.group(1)
        p = p if p.suffix == ".tex" else p.with_name(p.name + ".tex")
        return source(p) if p.exists() else ""
    return re.sub(r"\\input\{([^}]+)\}", insert, text)


def group(text, i):
    """The braced group that opens at i, and the place after it."""
    depth = 0
    for j in range(i, len(text)):
        if text[j] in "{}" and text[j - 1] != "\\":
            depth += 1 if text[j] == "{" else -1
            if depth == 0:
                return text[i + 1:j], j + 1
    raise ValueError("open brace")


def statements(path):
    """(number with its kind, title, labels) for every numbered statement, in order."""
    text = source(path)
    text = text[text.index(r"\begin{document}"):]
    section = count = 0
    appendix = False
    out = []
    for m in re.finditer(r"\\section\{|\\appendix\b|\\begin\{(" + "|".join(KINDS) + r")\}", text):
        if m.group(0) == r"\section{":
            section, count = section + 1, 0
            continue
        if m.group(0) == r"\appendix":
            appendix, section = True, 0
            continue
        kind = m.group(1)
        count += 1
        body = text[m.end():text.index(r"\end{" + kind + "}", m.end())]
        start = len(body) - len(body.lstrip())
        title, labels = "", []
        if kind in PREFIX:
            title, j = group(body, start)
            label, _ = group(body, j + len(body[j:]) - len(body[j:].lstrip()))
            labels += [PREFIX[kind] + ":" + label] if label else []
        elif body[start:start + 1] == "[":
            depth = 0
            for j in range(start, len(body)):
                depth += (body[j] == "[") - (body[j] == "]")
                if depth == 0:
                    title = body[start + 1:j]
                    break
        plain = re.sub(r"\\begin\{(equation|align|gather|multline)\*?\}.*?\\end\{\1\*?\}", "", body, flags=re.S)
        labels += re.findall(r"\\label\{([^}]+)\}", plain)
        title = re.sub(r"\\texorpdfstring\{((?:[^{}]|\{[^{}]*\})*)\}\{[^{}]*\}", r"\1", " ".join(title.split()))
        title = title.replace("--", "–")
        out.append((f"{KINDS[kind]} {chr(64 + section) if appendix else section}.{count}", title, labels))
    return out


def names(root, libraries):
    """Full name -> (file, line) for every declaration of the libraries that are in root."""
    found = {}
    for lib in libraries:
        files = sorted((root / lib).rglob("*.lean")) + [root / (lib + ".lean")]
        for f in files:
            if not f.exists():
                continue
            spaces = []
            for number, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
                if m := re.match(r"namespace (\S+)", line):
                    spaces.append(m.group(1))
                elif re.match(r"(noncomputable )?section\b", line):
                    spaces.append(None)
                elif re.match(r"end\b", line) and spaces:
                    spaces.pop()
                elif m := re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:protected|noncomputable|nonrec) )*"
                                   r"(?:theorem|lemma|def|abbrev|structure|alias) ([^\s:({\[]+)", line):
                    n = m.group(1)
                    full = n[7:] if n.startswith("_root_.") else ".".join([s for s in spaces if s] + [n])
                    found.setdefault(full, (f.relative_to(root).as_posix(), number))
    return found


def texname(name):
    """A Lean name that can break after a dot or an underscore."""
    return r"\texttt{" + name.replace("_", r"\_\allowbreak ").replace(".", r".\allowbreak ") + "}"


def texnote(row):
    """The remark for the table of the paper. `tex` in statements.toml replaces `note` where that needs formulas."""
    note = row.get("tex", row.get("note", ""))
    if "tex" not in row and re.search(r"[^\x00-\x7f–’]|[`*/<>=_^&%#$\\]", note):
        raise ValueError(f"{row['label']}: this note needs a tex version: {note}")
    return note


def texfile(paper, found, rows, where, commit):
    """leanlinks.tex: a mark for each statement that Lean has, and the table."""
    short = commit[:7]
    stem = paper["file"].removeprefix("Papers/").removesuffix(".lean")
    marks, checked, skipped = [], [], {}
    shown = [k for number, _, labels in found if number.split()[0] in ("Lemma", "Proposition")
             for l in labels if l in rows and rows[l]["status"] in ("proved", "part") for k in rows[l]["lean"]]
    home = {k.split(".")[0] for k in shown}
    home = home.pop() + "." if len(home) == 1 else ""          # one library for all names: it goes to the head of the table
    for number, _, labels in found:
        row = next(rows[l] for l in labels if l in rows)
        label, note, part = row["label"], texnote(row), row["status"] == "part"
        kind, n = number.lower().split()
        if row["status"] in ("proved", "part"):
            start = f"Papers.{stem}.{kind}_{n.replace('.', '_')}"
            own = [k for k in where if k == start or k.startswith(start + "_")]
            if kind in ("theorem", "corollary") and not own:
                raise ValueError(f"{paper['title']}: {number} is not in lean/{paper['file']}")
            if own:
                file, line = min((where[k] for k in own), key=lambda v: v[1])
                lean = rf"\leanlink{{{file}\#L{line}}}{{{texname(start.split('.')[-1])}}}"
            else:
                file, line = where[row["lean"][0]]
                lean = ", ".join(rf"\leanlink{{{where[k][0]}\#L{where[k][1]}}}{{{texname(k.removeprefix(home))}}}" for k in row["lean"])
            marks.append(rf"\leantarget{{{label}}}{{{file}\#L{line}}}{{{'Lean, part' if part else 'Lean'}}}")
            checked.append(rf"\Cref{{{label}}} & {lean} & {'In part. ' if part else ''}{note} \\")
        else:
            skipped.setdefault(note, []).append(label)
    out = ["% Written by uniform_gap/statements.py from statements.toml. Do not edit.",
           r"\makeatletter",
           rf"\newcommand{{\leancommit}}{{\href{{https://github.com/johnzfitch/five-valent-volume-gap/tree/{commit}/lean}}{{\texttt{{{short}}}}}}}",
           rf"\newcommand{{\leanlink}}[2]{{\href{{https://github.com/johnzfitch/five-valent-volume-gap/blob/{commit}/lean/#1}}{{#2}}}}",
           rf"\newcommand{{\leanpaper}}{{\leanlink{{{paper['file']}}}{{{texname('lean/' + paper['file'])}}}}}",
           r"% A mark in the right margin. It is set below the first line of the statement and takes no space.",
           r"\newcommand{\leanmargin}[2]{\leavevmode\vadjust{\vbox to 0pt{\kern-\dp\strutbox\hbox to \linewidth{\hss",
           r"  \rlap{\kern\dimexpr(\textwidth-\linewidth)/2+9pt\relax\smash{\leanlink{#1}{\sffamily\scriptsize #2}}}}\vss}}\ignorespaces}",
           r"\newcommand{\leantarget}[3]{\@namedef{lean@#1}{\leanmargin{#2}{#3}}}",
           r"\newcommand{\lean}[1]{\@ifundefined{lean@#1}{\PackageError{leanlinks}{No Lean link for #1}{}}{\@nameuse{lean@#1}}}",
           r"\makeatother", *marks,
           r"\newcommand{\leantable}{{\small\setlength{\tabcolsep}{5pt}\renewcommand{\arraystretch}{1.12}%",
           r"\begin{longtable}{@{}>{\raggedright\arraybackslash}p{0.19\linewidth}>{\raggedright\arraybackslash}p{0.42\linewidth}>{\raggedright\arraybackslash}p{0.34\linewidth}@{}}",
           r"\toprule", "Statement & Name in Lean" + (rf" (lemmas and propositions in {texname(home[:-1])})" if home else "") + r" & Remark \\", r"\midrule", r"\endhead", r"\bottomrule", r"\endfoot", *checked]
    if skipped:
        out += [r"\midrule", r"\multicolumn{3}{@{}l}{\emph{Not checked in Lean}}\\*"]
        out += [rf"\multicolumn{{2}}{{@{{}}>{{\raggedright\arraybackslash}}p{{0.62\linewidth}}}}{{\Cref{{{','.join(ls)}}}}} & {note} \\" for note, ls in skipped.items()]
    return "\n".join(out + [r"\end{longtable}}}", ""])


def at_commit(commit):
    """The folder lean/ at that commit, in a temporary folder."""
    data = subprocess.run(["git", "-C", str(HERE.parent), "archive", commit, "lean"], capture_output=True, check=True).stdout
    folder = tempfile.TemporaryDirectory()
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        tar.extractall(folder.name, filter="data")
    return folder


def main():
    if not LEAN.is_dir():
        sys.exit("run this in the repository five-valent-volume-gap, which has the folder lean/")
    data = tomllib.loads((HERE / "statements.toml").read_text(encoding="utf-8"))
    libraries, papers, archive = data["libraries"], data["paper"], data["archive"]
    bad = []
    public = [k for k, v in libraries.items() if v]
    where = names(LEAN, public)
    if "--lean" in sys.argv:
        where |= names(Path(sys.argv[sys.argv.index("--lean") + 1]), [k for k, v in libraries.items() if not v])

    def lean(full, paper):
        lib, short = full.split(".", 1)
        if lib not in libraries:
            bad.append(f"{paper}: unknown library in {full}")
        if (libraries.get(lib) or "--lean" in sys.argv) and full not in where:
            bad.append(f"{paper}: no {full} in Lean")
        return f"[`{short}`]({WEB}{where[full][0]})" if libraries.get(lib) and full in where else f"`{full}`"

    def cells(row, paper):
        ns = row.get("lean", [])
        if row["status"] not in STATUS:
            bad.append(f"{paper}: status {row['status']}")
        if row["status"] in ("proved", "part") and not ns:
            bad.append(f"{paper}: {row.get('label', row.get('place'))} has no Lean name")
        return ", ".join(lean(n, paper) for n in ns), STATUS[row["status"]], row.get("note", "")

    tables, summary, total, files = [], [], Counter(), {}
    folder = at_commit(data["commit"])
    fixed = names(Path(folder.name) / "lean", [*public, "Papers"])
    for p in papers:
        found, rows = statements(HERE / p["source"]), {r["label"]: r for r in p["statement"]}
        old, count, lines, used = bool(p.get("drafts")), Counter(), [], set()
        for number, title, labels in found:
            hit = [l for l in labels if l in rows]
            if len(hit) != 1:
                bad.append(f"{p['title']}: {number} ({', '.join(labels) or 'no label'}) has {len(hit)} entries")
                continue
            row = rows[hit[0]]
            used.add(hit[0])
            count[row["status"]] += 1
            ns, status, note = cells(row, p["title"])
            was = "; ".join(f"*{archive[d]}*, {n}" for d, n in row.get("was", []))
            lines.append(f"| {number}{': ' + title if title else ''} | {status} | {ns} | {note} |" + (f" {was} |" if old else ""))
        bad += [f"{p['title']}: entry {l} fits no statement" for l in rows if l not in used]
        claims = []
        for c in p.get("claim", []):
            ns, status, note = cells(c, p["title"])
            claims.append(f"| {c['place']}: {c['text']} | {status} | {ns} | {note} |" + (" |" if old else ""))
        total += count
        if p.get("file") and not bad:
            try:
                files[(HERE / p["source"]).parent / "leanlinks.tex"] = texfile(p, found, rows, fixed, data["commit"])
            except (KeyError, ValueError) as e:
                bad.append(str(e))
        file = p.get("file")
        if file and not (LEAN / file).is_file():
            bad.append(f"{p['title']}: no file lean/{file}")
        link = f"[`{file}`]({WEB}{file})" if file else ""
        anchor = re.sub(r"[^a-z0-9 -]", "", p["title"].lower()).replace(" ", "-")
        summary.append(f"| [*{p['title']}*](#{anchor}) | {len(found)} | " + " | ".join(str(count[s] or "") for s in STATUS) + f" | {link} |")
        head = "| Statement | State | Lean | Note |" + (" In the draft |" if old else "")
        rule = "|---|---|---|---|" + ("---|" if old else "")
        pdf = p["source"].removesuffix(".tex") + ".pdf"
        guide = f", [guide]({p['guide']})" if p.get("guide") else ""
        tables += [f"## {p['title']}", "", f"[PDF]({pdf}){guide}" + (f", Lean: {link}" if file else ""), "", head, rule, *lines, ""]
        if claims:
            tables += ["Claims without a number:", "", head, rule, *claims, ""]
    summary.append(f"| **Together** | {sum(total.values())} | " + " | ".join(str(total[s]) for s in STATUS) + " | |")
    if bad:
        sys.exit("\n".join(bad))
    waiting = [l for l, v in libraries.items() if not v]
    intro = data["intro"].strip()
    if waiting:
        intro += "\n\n" + data["waiting"].strip() + " " + ", ".join(f"`{l}`" for l in waiting) + "."
    out = "\n".join(["# Every statement, and what is proved in Lean", "", intro, "",
                     "| Paper | Statements | " + " | ".join(s[0].upper() + s[1:] for s in STATUS.values()) + " | Lean file |",
                     "|---|---|---|---|---|---|---|", *summary, "", *tables]).rstrip() + "\n"
    files[HERE / "statements.md"] = out
    for target, text in files.items():
        if "--check" in sys.argv:
            if not target.exists() or target.read_text(encoding="utf-8") != text:
                sys.exit(f"{target.name} in {target.parent} is out of date: run python statements.py")
        else:
            target.write_text(text, encoding="utf-8", newline="\n")
    print(f"{sum(total.values())} statements in {len(papers)} papers: " + ", ".join(f"{total[s]} {STATUS[s]}" for s in STATUS))


if __name__ == "__main__":
    main()
