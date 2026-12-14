"""Exact coefficient checks for the two repairs and whole-bin packing.

Python 3. Integer bit masks encode disjoint slots in a scalar coefficient
model. No approximation to a gauge field, word or path measure is made.
"""
from fractions import Fraction as F
import random

rng = random.Random(51029)


def clean(a):
    return {i: x for i, x in a.items() if x}


def add(a, b):
    out = a.copy()
    for i, x in b.items():
        out[i] = out.get(i, 0) + x
    return clean(out)


def scale(a, t):
    return clean({i: x*t for i, x in a.items()})


def mul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if not (i & j):
                out[i | j] = out.get(i | j, 0) + x*y
    return clean(out)


def exp0(a):
    assert not a.get(0)
    out = power = {0: F(1)}
    degree = 0
    while power:
        degree += 1
        power = scale(mul(power, a), F(1, degree))
        out = add(out, power)
    return out


def series(slots, constant=False):
    return clean({i: F(rng.randint(-2, 2), rng.randint(1, 4))
                  for i in range(0 if constant else 1, 1 << slots)
                  if rng.randint(0, 3) == 0})


def insert_masks(q, shift):
    return {i | (mask << shift): x
            for mask, a in q.items() for i, x in a.items()}


def coeff(a, shift, mask):
    return {i % (1 << shift): x for i, x in a.items() if (i >> shift) == mask}


def repair(count=20, failures=3, slots=4):
    total = zero = 0
    for _ in range(count):
        q = {i: series(slots, True) for i in range(1, 1 << failures)}
        raw = series(slots)
        G = [series(slots) for _ in range(failures)]
        scalar = [F(rng.randint(1, 7), rng.randint(1, 7)) for _ in G]
        def shift(I):
            s, g = F(1), {}
            for p in range(failures):
                if I & (1 << p):
                    g = add(g, G[p])
                    s *= scalar[p]
            return s, g
        qp = {}
        for I, a in q.items():
            s, g = shift(I)
            qp[I] = scale(mul(a, exp0(scale(g, -1))), s)
        before = exp0(add(raw, insert_masks(q, slots)))
        packed = exp0(insert_masks(qp, slots))
        for B in range(1 << failures):
            s, g = shift(B)
            actual = scale(mul(coeff(packed, slots, B), exp0(add(raw, g))), 1/s)
            expected = coeff(before, slots, B)
            assert actual == expected
            total += 1 << slots
            zero += 0 not in expected
    print("Scalar and marked repairs,", total, "rational coefficient comparisons")
    print("Selections with zero scalar body", zero)
    assert zero > 0


def pack(count=35):
    # Three bins with two child slots each. Expansion by unordered lists
    # of nonoverlapping entries gives the exponential with disjoint slots.
    bins = (3, 12, 48)
    count_checked = 0
    def proj(D):
        return sum(1 << i for i, b in enumerate(bins) if D & b)
    def lift(Y):
        return sum(b for i, b in enumerate(bins) if Y & (1 << i))
    def connected(entries):
        used = proj(entries[0])
        while True:
            new = used
            for i in entries:
                if proj(i) & used:
                    new |= proj(i)
            if new == used:
                return all(proj(i) & used for i in entries)
            used = new
    for _ in range(count):
        refs = {1 << i: F(rng.randint(-2, 4), 3) for i in range(6)}
        extra = series(6)
        P = exp0(add(refs, extra))
        expected = clean({Y: P.get(lift(Y), 0) for Y in range(8)})
        bare = exp0(refs)
        connected_log = {1 << i: bare.get(b, 0) for i, b in enumerate(bins)}
        choices = sorted(extra)
        def fill(start, used, val, entries):
            if entries and connected(entries):
                Y = proj(used)
                connected_log[Y] = connected_log.get(Y, 0) + val*bare.get(lift(Y) ^ used, 0)
            for i in range(start, len(choices)):
                d = choices[i]
                if not used & d:
                    fill(i+1, used | d, val*extra[d], entries+[d])
        fill(0, 0, F(1), [])
        assert exp0(connected_log) == expected
        count_checked += 8
    print("Whole-bin packing,", count_checked, "rational coefficient comparisons")


if __name__ == "__main__":
    repair()
    pack()
