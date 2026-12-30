"""Finite checks of the classification table and the hand count in Appendix A.

Use exact integer determinants throughout. Only the Python standard library
is needed. The spectral estimates have separate checks.
"""
from itertools import combinations, permutations, product
from math import prod

LABELS = (1, 2, 3, 4, 5)
TRIPLES = tuple(combinations(LABELS, 3))
CASES = (
    ("5.0", (), "12345", (0, 0, 0, 0), 24),
    ("5.1", (1, 2), "34512", (2, 0, 0, 0), 120),
    ("5.2", (1,), "12543", (2, 2, 2, 0), 120),
    ("5.3", (1, 3), "23145", (4, 2, 2, 0), 120),
)


def det_sign(u, v, w):
    a, b, c = u
    d, e, f = v
    g, h, i = w
    det = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    assert det != 0
    return 1 if det > 0 else -1


def signs(columns):
    return tuple(det_sign(columns[a-1], columns[b-1], columns[c-1])
                 for a, b, c in TRIPLES)


def sigma(word):
    E = dict(zip(TRIPLES, word))
    return tuple(E[i, j, k]-E[i, j, 5]+E[i, k, 5]-E[j, k, 5]
                 for i, j, k in combinations(LABELS[:4], 3))


def normalized_columns():
    axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    for a in product((1, -1), repeat=3):
        for p in permutations(range(4)):
            b = tuple(si*(ti-p[0]) for si, ti in zip(a, p[1:]))
            word = signs(axes+(a, b))
            yield word
            yield tuple(-s for s in word)


def moment_columns(marks):
    return tuple((s, s*i, s*i*i) for i in LABELS
                 for s in (-1 if i in marks else 1,))


def decode(word):
    p = {i:prod(s for ijk, s in zip(TRIPLES, word) if i not in ijk)
         for i in LABELS}
    marked = {i for i in LABELS if p[i]*sum(p.values()) < 0}
    # Undo the marked reversals and compare the other four labels through 1.
    cyclic = {ijk:s*prod(-1 if a in marked else 1 for a in ijk)
              for ijk, s in zip(TRIPLES, word)}
    def before(i, j):
        return cyclic[1, i, j] == 1 if i < j else cyclic[1, j, i] == -1
    rank = {i:sum(before(j, i) for j in LABELS[1:] if j != i)
            for i in LABELS[1:]}
    assert sorted(rank.values()) == list(range(4))
    order = (1, *sorted(rank, key=rank.get))
    return order, marked


def permute(cols, labels):
    return tuple(cols[i-1] for i in labels)


def main():
    normal = set(normalized_columns())
    assert len(normal) == 384
    words = set()
    for tail in permutations(LABELS[1:]):
        order = (1, *tail)
        for count in range(3):
            for marks in combinations(LABELS, count):
                cols = moment_columns(marks)
                by_label = dict(zip(order, cols))
                word = signs(tuple(by_label[i] for i in LABELS))
                assert word not in words
                words.add(word)
                assert decode(word) == (order, {order[i-1] for i in marks})
    assert words == normal
    print("Two constructions and unique cyclic decoding agree on", len(words), "words")
    reduced = set()
    covered = set()
    for name, marks, order, expected, count in CASES:
        cols = moment_columns(marks)
        assert sigma(signs(permute(cols, map(int, order)))) == expected
        orbit = {signs(permute(cols, p)) for p in permutations(LABELS)}
        assert len(orbit) == count and not orbit.intersection(covered)
        vectors = {sigma(word) for word in orbit}
        assert not reduced.intersection(vectors)
        assert all((4 in map(abs, s)) == (name == "5.3") for s in vectors)
        covered.update(orbit)
        reduced.update(vectors)
        print(name, order, expected, len(orbit), "configurations,", len(vectors), "reduced vectors")
    assert covered == normal and len(reduced) == 171
    print("All four orbits and 171 reduced vectors accounted for.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python assertions.")
    main()

