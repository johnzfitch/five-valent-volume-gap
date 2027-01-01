"""Write <Library>/CORRESPONDENCE.md for each library: every row of COVERAGE.md, followed by the Lean statements it names, copied from the
source without their proofs. Run from `lean/`:  python -X utf8 generators/correspondence.py [--check] [--to folder]
With --check nothing is written; the script reports the names it cannot find and the files that are out of date."""
import re, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIBS = {1: "VolumeGap", 2: "UniformGap", 3: "SharpHalfGap", 4: "ThreeSpin", 5: "SharpSlope", 6: "LowerDegrees", 7: "SquareRootGrowth", 8: "HalfStrip", 9: "AngularModes", 10: "HarmonicGap", 11: "FixedDifferences", 12: "FreeEnd",
        13: "ThreeHarmonic", 14: "PhaseRule", 15: "Separation", 16: "LevelCrossing", 17: "HearingSpins", 18: "SixCoefficients", 19: "ZeroWaves", 20: "WaveTransform", 21: "TwoReflections", 22: "ThreePairings", 23: "PrescribedMean", 24: "ConservedQuantity", 25: "PairingMeasurements"}
KEY = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|class|instance)\s+([^\s:({\[]+)")
OPEN, CLOSE = "([{⟨", ")]}⟩"


def blank_comments(text):
    """The text with comments replaced by blanks of the same length, so that positions stay valid."""
    out, i, depth = list(text), 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth += 1; out[i] = out[i + 1] = " "; i += 2; continue
        if two == "-/" and depth:
            depth -= 1; out[i] = out[i + 1] = " "; i += 2; continue
        if depth:
            if text[i] != "\n": out[i] = " "
        elif two == "--":
            while i < len(text) and text[i] != "\n":
                out[i] = " "; i += 1
            continue
        i += 1
    return "".join(out)


def declarations(path):
    """(full name, kind, source of the statement) for each declaration of a file."""
    text = path.read_text(encoding="utf-8"); clean = blank_comments(text)
    spaces, pos = [], 0
    for line in clean.split("\n"):
        start, pos = pos, pos + len(line) + 1
        m = re.match(r"(namespace|section|noncomputable section|end)\b\s*(\S*)", line)
        if m:
            if m[1] == "end":
                if spaces: spaces.pop()
            else:
                spaces.append(m[2] if m[1] == "namespace" else "")
            continue
        m = KEY.match(line)
        if not m: continue
        kind, name = m[1], m[2]
        if kind in ("theorem", "lemma"):
            i, d, lets = start, 0, 0          # a `:=` that belongs to a `let` of the statement does not end it
            while i < len(clean):
                c = clean[i]
                if c in OPEN: d += 1
                elif c in CLOSE: d -= 1
                elif d == 0 and re.match(r"let\s", clean[i:i + 4]) and not clean[i - 1].isalnum(): lets += 1
                elif d == 0 and clean.startswith(":=", i):
                    if not lets: break
                    lets -= 1; i += 1
                elif d == 0 and c == "\n" and re.match(r"\n\s*\| [^\n|(]*=>", clean[i:i + 200]): break
                i += 1
            end = i
        else:
            m2 = re.search(r"\n\s*\n|\n(?=\S)", clean[start:])
            end = start + m2.start() if m2 else len(clean)
        full = name[6:] if name.startswith("_root_.") else ".".join([s for s in spaces if s] + [name])
        yield full, kind, text[start:end].rstrip()


def index(lib):
    found = {}
    for p in sorted((ROOT / lib).glob("*.lean")):
        for full, kind, src in declarations(p):
            found.setdefault(full, (p.name, kind, src))
    return found


def lookup(name, own, everywhere):
    for table in (own, everywhere):
        hits = [f for f in table if f == name or f.endswith("." + name)]
        if hits: return min(hits, key=len), table[min(hits, key=len)]
    return None


TOKEN = re.compile(r"[^\W\d][\w.'₀-₉]*")
BINDER = re.compile(r"[({\[⦃]([^(){}\[\]:]*?):(?!=)|(?:[∀∃λ]|∃!|\bfun\b|[∑∏⨆⨅])\s*([^,:∈=↦<≤≠(]*)")
DEFS = ("def", "abbrev", "structure", "class")


FILES = {}


def scope(where):
    """The files of this project that `where` imports, directly or not, and the names that its `variable` lines bind."""
    if where not in FILES:
        text = blank_comments((ROOT / where).read_text(encoding="utf-8")); seen = {where}
        for m in re.findall(r"^import ([\w.]+)", text, re.M):
            q = m.replace(".", "/") + ".lean"
            if (ROOT / q).exists(): seen |= scope(q)[0]
        lines = "\n".join(re.findall(r"^variable\b.*(?:\n[ \t]+.*)*", text, re.M))
        FILES[where] = seen, {w for m in BINDER.finditer(lines) for w in (m[1] or "").split()}
    return FILES[where]


def definitions(texts, own, everywhere):
    """The definitions of these libraries that the texts use, directly or through other definitions, in the order of their first use. A text is
    a pair of a file and a piece of its source; only definitions from the files that it imports are used."""
    last = {}
    for table in (everywhere, own):          # the library's own definitions win
        for f, v in table.items():
            if v[1] in DEFS: last.setdefault(f.split(".")[-1], {})[f] = v
    seen, queue, shown = set(), list(texts), {t for _, t in texts}
    while queue:
        where, src = queue.pop(0); src = blank_comments(src); files, variables = scope(where)
        bound = variables | {w for m in BINDER.finditer(src) for w in (m[1] or m[2] or "").split()}
        for tok in TOKEN.findall(src):
            tok = tok.strip("."); parts = tok.split(".")
            if tok in bound or len(tok) < 2: continue
            hits = [f for f in last.get(parts[-1], {}) if f == tok or f.endswith("." + tok) or parts[0] in bound]
            hits = [f for f in hits if (own.get(f) or everywhere[f])[0] in files]
            hits = [f for f in hits if f in own] or hits
            for f in [min(hits, key=len)] if hits else []:
                hit = own.get(f) or everywhere[f]
                if f in seen or hit[2] in shown: continue
                seen.add(f); queue.append((hit[0], hit[2])); yield hit


def main():
    check = "--check" in sys.argv
    target = pathlib.Path(sys.argv[sys.argv.index("--to") + 1]) if "--to" in sys.argv else ROOT
    tables = {n: index(lib) for n, lib in LIBS.items()}
    pool = lambda ns: {f: (LIBS[n] + "/" + v[0], v[1], v[2]) for n in reversed(ns) for f, v in tables[n].items()}
    first, every = pool([n for n in LIBS if n <= 7]), pool(list(LIBS))          # papers 1 to 7 do not use the libraries of the later ones
    bad = 0
    for sec in re.split(r"\n(?=## )", (ROOT / "COVERAGE.md").read_text(encoding="utf-8")):
        m = re.match(r"## (\d+)\. (.*?) \(`", sec)
        if not m: continue
        n, title = int(m[1]), m[2]; everywhere = first if n <= 7 else every; own = {f: (LIBS[n] + "/" + v[0], v[1], v[2]) for f, v in tables[n].items()}
        printed = []
        out = [f"# {title}: paper statements next to Lean statements", "",
               "Generated by `../generators/correspondence.py` from `../COVERAGE.md` and the sources; do not edit. Each section is a row of the",
               "coverage table with the Lean statements that it names, copied without their proofs. `variable` lines of a file are not repeated.",
               "The last section has the definitions that the statements use, directly or through others. The script finds them by name, so it can list a few too many.", ""]
        for row in re.findall(r"^\| (.*) \|$", sec, re.M):
            cells = [c.strip() for c in re.split(r"(?<!\\) \| ", row)]
            if len(cells) < 3 or cells[0] in ("Statement",) or set(cells[0]) <= {"-", "|"}: continue
            out += [f"## {cells[0]}", "", f"Status: {cells[2]}", ""]
            for name in re.findall(r"`([^`]+)`", cells[1]):
                if "…" in name or name.endswith(".lean") or not re.match(r"^[\w.'₀-₉]+$", name): continue
                hit = lookup(name, own, everywhere)
                if not hit:
                    print("NOT FOUND", LIBS[n], name); bad += 1; continue
                full, (where, kind, src) = hit
                out += ["```lean", f"-- {where}", src, "```", ""]; printed.append((where, src))
        out += ["## Definitions that these statements use", ""]
        for where, kind, src in definitions(printed, own, everywhere): out += ["```lean", f"-- {where}", src, "```", ""]
        path = target / LIBS[n] / "CORRESPONDENCE.md"; new = "\n".join(out)
        if check:
            if not path.exists() or path.read_text(encoding="utf-8") != new: print("OUT OF DATE", path.name, LIBS[n])
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(new, encoding="utf-8", newline="")
            print(LIBS[n], len(new.split("\n")), "lines")
    print("names not found:", bad)


main()
