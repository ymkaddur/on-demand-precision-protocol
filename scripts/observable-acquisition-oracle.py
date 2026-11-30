"""Dependency-free oracle for the finite observable-acquisition claims."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd


def finite_certificates():
    worlds = list(product((0, 1), repeat=3))
    count = 0
    for hypothesis in product((0, 1), repeat=len(worlds)):
        for target, reference in enumerate(worlds):
            alternatives = [old for index, old in enumerate(worlds) if hypothesis[target] != hypothesis[index]]
            for width in range(4):
                for reads in combinations(range(3), width):
                    witnesses = sum(any(reference[j] != x[j] for j in reads) for x in alternatives)
                    by_examples = all(hypothesis[index] == hypothesis[target] for index, x in enumerate(worlds)
                                      if [x[j] for j in reads] == [reference[j] for j in reads])
                    assert by_examples == (witnesses == len(alternatives))
                    count += 1
    return count


def scalar_update():
    count = 0
    for d1, d2, common, mark, weight in product((Q(1), Q(2), Q(3)), (Q(1), Q(2), Q(3)), range(-2, 3),
                                                range(-2, 3), (Q(1, 2), Q(1), Q(2))):
        n1, n2 = d1 * common, d2 * common
        assert n1 / d1 == n2 / d2
        y1, y2 = (n1 + weight * mark) / (d1 + weight), (n2 + weight * mark) / (d2 + weight)
        assert (y1 == y2) == (d1 == d2 or common == mark)
        count += 1
    return count


def projective_dots():
    count = 0
    for row in product(range(-2, 3), repeat=3):
        scale = gcd(*row) * (-1 if next((x for x in row if x), 0) < 0 else 1)
        primitive = tuple(x // scale if scale else 0 for x in row)
        assert tuple(scale * x for x in primitive) == row
        for operand in product(range(-1, 2), repeat=3):
            direct = sum(u * v for u, v in zip(row, operand, strict=True))
            factored = scale * sum(u * v for u, v in zip(primitive, operand, strict=True))
            assert direct == factored
            count += 1
    return count


def marked_translations():
    records = [(-1, -1), (1, 1), (1, 0)]
    translated = [(k + shift, v) for k, v in records for shift in (0, 0, 3)]
    def evaluate(memory, point):
        terms = [(point**k, v) for k, v in memory]
        return sum(w * v for w, v in terms) / sum(w for w, _ in terms)
    for q in (Q(1, 3), Q(1, 2), Q(1), Q(2), Q(4)):
        assert evaluate(records, q) == evaluate(translated, q)
        assert evaluate(records + [(0, 2)], q) != evaluate(translated + [(0, 2)], q)
    return 5


if __name__ == "__main__":
    assert __debug__
    print({"certificates": finite_certificates(), "updates": scalar_update(),
           "projective_products": projective_dots(), "marked_translation_queries": marked_translations()})
