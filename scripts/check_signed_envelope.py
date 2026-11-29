"""Compare the signed formula against an independent rational optimizer in dimension three."""
from fractions import Fraction
from itertools import product

def check():
    cases = 0
    face_ties = 0
    intervals = ((0, 0), (0, 2), (1, 1), (1, 3))
    for bounds in product(intervals, repeat=3):
        if not any(lo > 0 for lo, _ in bounds):
            continue
        corners = set(product(*bounds))
        for marks in product((-2, 0, 3), repeat=3):
            exact = min(Fraction(sum(w*v for w, v in zip(point, marks)), sum(point))
                        for point in corners)
            for threshold in (Fraction(0), Fraction(1, 3), exact):
                signed = sum(min(lo*(v-threshold), hi*(v-threshold))
                             for (lo, hi), v in zip(bounds, marks))
                assert (signed > 0) == (exact > threshold)
                attained = tuple(lo if v >= threshold else hi for (lo, hi), v in zip(bounds, marks))
                assert attained in corners
                assert sum(w*(v-threshold) for w, v in zip(attained, marks)) == signed
                face_ties += signed == 0
                cases += 1
    assert min(1, 3) + min(-1, -3) == -2 and min(1-1, 3-3) == 0
    def mean(weights, marks):
        return Fraction(sum(w*v for w, v in zip(weights, marks)), sum(weights))

    first, second = (0, 1), (1, 0)
    assert mean((1, 1), first) == mean((1, 1), second)
    assert mean((1, 2), first) != mean((1, 2), second)
    return cases, face_ties

if __name__ == "__main__":
    print("cases, attained ties:", check())
