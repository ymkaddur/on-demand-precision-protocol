"""Exact rational decision for every shared continuation and a constructive witness when it fails."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse, json


def read(z,n,s,u):
    return (n+s*u)/(z+s)


def counter(e,z,n,w,m,low,high):
    assert z>0 and w>0 and e>=0 and low<=high
    A=n*w-m*z
    for u in (low,high):
        B=n-m+(w-z)*u
        for sign in (-1,1):
            b=e*(z+w)-sign*B
            c=e*z*w-sign*A
            if c<0: s=F(0)
            elif b>=0: continue
            elif e==0: s=-c/b+1
            elif b*b>4*e*c: s=-b/(2*e)
            else: continue
            assert s>=0 and abs(read(z,n,s,u)-read(w,m,s,u))>e
            return s,u
    return None


def test(small=False):
    zs=[F(1),F(2)] if small else [F(1,2),F(1),F(2),F(4)]
    ys=[F(-1),F(0),F(1)] if small else [F(-1),F(-1,3),F(0),F(1,2),F(1)]
    eps=[F(0),F(1,3),F(1)] if small else [F(0),F(1,8),F(1,3),F(1,2),F(1),F(2)]
    labels=[(F(-1),F(1)),(F(0),F(0)),(F(0),F(2))]
    # Independent interval proof by the quadratic Bernstein coefficients after s=t/(1-t).
    # The two endpoint coefficients are c and e. The middle coefficient is b/2.
    # A nonnegative quadratic in the nonnegative basis (1-t,t) is copositive iff b >= -2 sqrt(c e).
    from math import comb
    assert comb(2,1)==2
    count=good=bad=hidden=0
    for z,w,a,y,e,(lo,hi) in product(zs,zs,ys,ys,eps,labels):
        n=z*a; m=w*y; failing=counter(e,z,n,w,m,lo,hi); count+=1
        bernstein_ok=True
        for u in (lo,(hi+lo)/2,hi):
            # Recover degree-2 coefficients independently from normalized differences at s=0,1 and the limit.
            for sig in (-1,1):
                c=(e-sig*(read(z,n,F(0),u)-read(w,m,F(0),u)))*z*w
                v=(e-sig*(read(z,n,F(1),u)-read(w,m,F(1),u)))*(z+1)*(w+1)
                b=v-c-e
                finite=(c>=0 and (b>=0 or b*b<=4*e*c))
                bernstein_ok=bernstein_ok and finite
            for s in (F(0),F(1,3),F(1),F(2),F(9)):
                observed=abs(read(z,n,s,u)-read(w,m,s,u))
                if failing is None:assert observed<=e
        assert bernstein_ok==(failing is None)
        if failing is None:good+=1
        else:
            bad+=1;hidden+=int(abs(a-y)<=e)
    assert counter(F(1,3),F(1),F(0),F(4),F(0),F(-1),F(1)) is None
    assert abs(read(F(1),F(0),F(2),F(1))-read(F(4),F(0),F(2),F(1)))==F(1,3)
    return dict(total=count,certified=good,constructive_witnesses=bad,passes_now_fails_future=hidden,
                mass_scale_control=dict(z=1,w=4,mean=0,future_mass=2,future_mark=1,attained_error="1/3"))


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--small",action="store_true");p.add_argument("--out",type=Path)
    a=p.parse_args();r=test(a.small)
    if a.out:
        b=(json.dumps(r,sort_keys=True,indent=2)+"\n").encode()
        if a.out.exists(): assert a.out.read_bytes()==b
        else: a.out.write_bytes(b)
    print(r)
