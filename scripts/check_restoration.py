"""Independently compare exact purchase enumeration with an augmenting-path min-cut."""

import argparse
from collections import deque
from itertools import combinations, product
import json
from pathlib import Path


def subsets(n):
    for k in range(n + 1):
        yield from map(set, combinations(range(n), k))


def enumerate_receipts(needs, base, prices, credits, startup):
    best = sum(credits)
    all_receipts = tuple(subsets(len(prices)))
    for take in subsets(len(needs)):
        missing_credit = sum(c for i, c in enumerate(credits) if i not in take)
        preparation = startup if take else 0
        for bought in all_receipts:
            if all(needs[i].issubset(base | bought) for i in take):
                cost = sum(prices[p] for p in bought) + preparation + missing_credit
                best = min(best, cost)
    return best


def augmenting_path(graph, source, sink):
    parent = {source: source}
    queue = deque([source])
    while queue and sink not in parent:
        u = queue.popleft()
        for v, capacity in enumerate(graph[u]):
            if capacity and v not in parent:
                parent[v] = u
                queue.append(v)
    return parent


def closure_cut(needs, base, prices, credits, startup):
    query_count, page_count = len(needs), len(prices)
    source, setup, sink = query_count + page_count, query_count + page_count + 1, query_count + page_count + 2
    graph = [[0] * (sink + 1) for _ in range(sink + 1)]
    reject = sum(credits)
    hard = reject + 1
    for i, pages in enumerate(needs):
        graph[source][i] = credits[i]
        graph[i][setup] = hard
        for page in pages - base:
            graph[i][query_count + page] = hard
    for page, price in enumerate(prices):
        graph[query_count + page][sink] = price
    graph[setup][sink] = startup
    initial = [row.copy() for row in graph]
    value = 0
    while True:
        parent = augmenting_path(graph, source, sink)
        if sink not in parent:
            break
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        sent = min(graph[u][v] for u, v in path)
        value += sent
        for u, v in path:
            graph[u][v] -= sent
            graph[v][u] += sent
    cut = sum(initial[u][v] for u in parent for v in range(sink + 1) if v not in parent)
    active = {i for i in parent if i < query_count}
    bought = {i - query_count for i in parent if query_count <= i < source}
    if value != cut or not all(needs[i].issubset(base | bought) for i in active):
        raise ArithmeticError("Maximum flow and feasible residual cut disagree")
    return value, sorted(active), sorted(bought)


def counted_acquisition(requests, capacity):
    resident = []
    misses = 0
    for request in requests:
        if request in resident:
            resident.remove(request)
        else:
            misses += 1
        resident.append(request)
        if len(resident) > capacity:
            resident.pop(0)
    return misses


def evaluate():
    all_masks = tuple(subsets(3))
    cases = 0
    groups_better = 0
    for demands in product(all_masks, repeat=4):
        for prices, credits, base, startup in (
            ((2, 7, 5), (5, 6, 3, 1), set(), 0),
            ((9, 6, 2), (5, 3, 7, 3), {0}, 5),
            ((3, 7, 11), (2, 10, 8, 10), {2}, 4),
            ((0, 3, 1), (2, 0, 1, 5), {1}, 0),
        ):
            brute = enumerate_receipts(demands, base, prices, credits, startup)
            cut, active, _ = closure_cut(demands, base, prices, credits, startup)
            if brute != cut:
                raise AssertionError((demands, prices, credits, base, startup, brute, cut))
            cases += 1
            if cut < sum(credits) and len(active) > 1 and all(
                startup + sum(prices[j] for j in demand - base) > credit
                for demand, credit in zip(demands, credits, strict=True)
            ):
                groups_better += 1
    synergy = [{0, 1}, {0, 2}, {0, 3}]
    cut, take, acquired = closure_cut(synergy, set(), [9, 3, 3, 3], [7] * 3, 1)
    if (cut, take, acquired) != (19, [0, 1, 2], [0, 1, 2, 3]):
        raise AssertionError("Expected cooperative acquisition to beat all singletons")
    sequence = "ABAB"
    expired = counted_acquisition(sequence, 1)
    full = counted_acquisition(sequence, 2)
    if (expired, full) != (4, 2):
        raise AssertionError("The repeated acquisition obstruction changed")
    return {"schema": 1, "exact_cases": cases, "groups_profitable_without_profitable_singletons": groups_better,
            "cooperation": {"reject_cost": 21, "minimum_cut": cut, "accepted": take, "acquired_pages": acquired,
                            "smallest_single_request_cost": 13, "credit_per_request": 7},
            "expiry_counterexample": {"sequence": sequence, "distinct": 2, "slots_1": expired, "slots_2": full}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    results = evaluate()
    with a.out.open("x", encoding="utf-8", newline="\n") as file:
        json.dump(results, file, sort_keys=True, indent=2)
        file.write("\n")
    print(results)
