"""Independent rational and high-precision checks of the centered read bounds."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product


def main():
    count = 0
    for mass, base, a, endpoint, slack in product(range(1, 5), range(1, 5),
                                                   range(-2, 3), range(-2, 3), range(3)):
        if base > mass:
            continue
        lo, hi = min(0, endpoint)-slack, max(0, endpoint)+slack
        original = F(endpoint + a*mass, mass)-a
        assert F(lo, base) <= original <= F(hi, base)
        count += 1
    with localcontext() as context:
        context.prec = 60
        for left, right, x, y in product(range(-3, 4), repeat=4):
            d = tuple(Decimal(s)/3 for s in (left, right, -left-right))
            v = tuple(Decimal(s)/5 for s in (x, y, -x-y))
            r, radius = max(map(abs, d)), max(map(abs, v))
            e = r.exp()
            cosh, sinh = (e + 1/e)/2, (e - 1/e)/2
            mass = sum(s.exp() for s in d)/3
            cov = abs(sum(s.exp()*w for s, w in zip(d, v, strict=True))/3)
            k2 = sum(s*s for s in d)/3
            v2 = sum(w*w for w in v)/3
            beta = (e-1-r)/(r*r) if r else Decimal(1)/2
            slack = Decimal("1e-54")
            assert -slack <= mass-1 <= min(cosh-1, beta*k2) + slack
            assert cov <= min(sinh*radius, e*(k2*v2).sqrt()) + slack
            count += 1
    print(f"{count} normalized-interval and centered-moment cases checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("requires assertions")
    main()
