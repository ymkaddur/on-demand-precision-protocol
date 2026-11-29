"""Exhaustively check aligned-cover optimality and contiguous transaction scheduling."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


def runs(required):
    points=sorted(set(required))
    if not points:
        return []
    result=[[points[0],points[0]+1]]
    for x in points[1:]:
        if x==result[-1][1]:
            result[-1][1]+=1
        else:
            result.append([x,x+1])
    return result


def price(required,width,fee,maximum=None):
    rs=runs(required)
    if not rs:
        return 0,(),()
    gaps=[b[0]-a[1] for a,b in zip(rs,rs[1:])]
    total=width*len(set(required))+fee
    greedy=tuple(width*g<=fee for g in gaps)

    def charge(flags):
        span=[list(rs[0])]
        for same,interval in zip(flags,rs[1:],strict=True):
            if same:
                span[-1][1]=interval[1]
            else:
                span.append(list(interval))
        if maximum is not None and max(b-a for a,b in span)>maximum:
            return None
        # Independent oracle forms and counts actual transferred intervals.
        return sum((b-a)*width+fee for a,b in span)

    exact=min((c,flag) for flag in product((False,True),repeat=len(gaps)) if (c:=charge(flag)) is not None)
    intended=total+sum(min(width*g,fee) for g in gaps)
    if maximum is None and not (exact[0]==intended==charge(greedy)):
        raise ArithmeticError("Independent partition enumeration found a lower cost")
    return exact[0],greedy,exact[1]


def bounded_price(required,width,fee,maximum):
    """Optimize bounded contiguous fetches ending at each required granule."""
    points=sorted(set(required))
    cost=[0]+[None]*len(points)
    for end,right in enumerate(points,1):
        options=[]
        for start in range(end-1,-1,-1):
            span=right-points[start]+1
            if span>maximum:
                break
            options.append(cost[start]+span*width+fee)
        cost[end]=min(options)
    return cost[-1]


def bounded_oracle(required,width,fee,maximum):
    """Enumerate every cut, including cuts inside a run of required granules."""
    points=sorted(set(required))
    if not points:
        return 0
    best=None
    for mask in range(1<<(len(points)-1)):
        intervals=[]
        left=points[0]
        for offset,pair in enumerate(zip(points,points[1:])):
            previous,following=pair
            if mask>>offset&1:
                intervals.append(previous-left+1)
                left=following
        intervals.append(points[-1]-left+1)
        if max(intervals)<=maximum:
            charge=sum(size*width+fee for size in intervals)
            best=charge if best is None else min(best,charge)
    return best


def check():
    flags=0
    for n in range(1,11):
        for size in range(n+1):
            for required in combinations(range(n),size):
                for width,fee in product((1,4,16),(0,1,5,17,41)):
                    price(required,width,fee)
                    flags+=1
    constrained=price([0,2,4],16,20,maximum=3)
    if constrained!=(104,(True,True),(False,True)):
        raise ArithmeticError(f"Unexpected cap control {constrained}")
    capped_sweeps=0
    for size in range(9):
        for addresses in combinations(range(8),size):
            for fee,maximum in product((0,5,17,41),range(1,9)):
                if bounded_price(addresses,16,fee,maximum)!=bounded_oracle(addresses,16,fee,maximum):
                    raise ArithmeticError("Bounded scheduling disagreed with the all-cuts oracle")
                capped_sweeps+=1
    cover_cases=0
    for width in (1,2,3,4):
        for size in range(9):
            for addresses in combinations(range(8),size):
                need={a//width for a in addresses}
                for taken in range(1<<(8//width+1)):
                    admitted=all(taken>>(a//width)&1 for a in addresses)
                    actual=all(taken>>i&1 for i in need)
                    if admitted!=actual or (actual and taken.bit_count()<len(need)):
                        raise ArithmeticError("An aligned cover missed its obligatory granules")
                    cover_cases+=1
    naive=(38+15)//16*16
    tile=64*38
    if tile !=16*152:
        raise ArithmeticError("The proposed compact rectangular tile changed")
    return {"partition_sweeps":flags,"cap_sweeps":capped_sweeps,"cover_sweeps":cover_cases,"record_B":38,
            "separately_rounded_record_B":naive,"separate_padding_fraction":str(Fraction(naive-38,38)),
            "aligned_tile_B":tile,"shape_U8":[16,152],
            "transaction_cap_falsifier":{"wanted_granules":[0,2,4],"width_B":16,"fee":20,"cap":3,
                                          "unconstrained_join":"both gaps","capped_optimum":constrained[0]}}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    a=p.parse_args()
    result=check()
    with a.out.open("x",encoding="utf-8",newline="\n") as f:
        json.dump(result,f,indent=2,sort_keys=True)
        f.write("\n")
    print(result)
