"""Exact rank bounds for the diagonal argument shift of gl(m|n).

Ranks are computed modulo a fixed prime. A matching lower/upper bound
certifies the rational dimension by the inclusion A_mu ⊆ C_mu.
"""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations_with_replacement


PRIME = 1_000_003


def add_scaled(target, source, scalar):
    for monomial, coefficient in source.items():
        value = (target.get(monomial, 0) + scalar * coefficient) % PRIME
        if value:
            target[monomial] = value
        else:
            target.pop(monomial, None)


class Span:
    def __init__(self):
        self.pivots = {}

    def add(self, vector):
        vector = dict(vector)
        while vector:
            pivot = min(vector)
            coefficient = vector[pivot]
            if pivot not in self.pivots:
                inverse = pow(coefficient, -1, PRIME)
                self.pivots[pivot] = {key: value * inverse % PRIME for key, value in vector.items()}
                return
            add_scaled(vector, self.pivots[pivot], -coefficient)

    def __len__(self):
        return len(self.pivots)


class Calculation:
    def __init__(self, m, n, shift):
        self.size = m + n
        self.shift = shift
        self.parity = tuple(i >= m for i in range(self.size))
        self.units = tuple((i, j) for i in range(self.size) for j in range(self.size))
        self.odd = tuple(self.parity[i] != self.parity[j] for i, j in self.units)
        self.unit_brackets = {
            (left, right): self.unit_bracket(left, right)
            for left in range(len(self.units))
            for right in range(len(self.units))
        }

    def unit(self, i, j):
        return self.size * i + j

    def unit_bracket(self, left, right):
        i, j = self.units[left]
        k, l = self.units[right]
        result = {}
        if j == k:
            result[(self.unit(i, l),)] = 1
        if l == i:
            coefficient = 1 if self.odd[left] and self.odd[right] else -1
            add_scaled(result, {(self.unit(k, j),): 1}, coefficient)
        return result

    def multiply_monomials(self, left, right):
        left_odd = tuple(i for i in left if self.odd[i])
        right_odd = tuple(i for i in right if self.odd[i])
        if set(left_odd).intersection(right_odd):
            return (), 0
        inversions = sum(i > j for i in left_odd for j in right_odd)
        return tuple(sorted(left + right)), 1 if inversions % 2 == 0 else -1

    def multiply(self, left, right):
        result = {}
        for m, a in left.items():
            for n, b in right.items():
                monomial, sign = self.multiply_monomials(m, n)
                if sign:
                    add_scaled(result, {monomial: 1}, a * b * sign)
        return result

    def zero_weight_monomials(self, degree):
        for monomial in combinations_with_replacement(range(len(self.units)), degree):
            exterior = [i for i in monomial if self.odd[i]]
            if len(exterior) != len(set(exterior)):
                continue
            weight = [0] * self.size
            for unit in monomial:
                i, j = self.units[unit]
                weight[i] += 1
                weight[j] -= 1
            if not any(weight):
                yield monomial

    def quadratic_action(self, terms):
        action = [{} for _ in self.units]
        for left, right, coefficient in terms:
            for k, image in enumerate(action):
                outer = self.multiply({(left,): 1}, self.unit_brackets[right, k])
                inner = self.multiply(self.unit_brackets[left, k], {(right,): 1})
                add_scaled(image, outer, coefficient)
                add_scaled(image, inner, -coefficient if self.odd[right] and self.odd[k] else coefficient)
        return action

    def quadratic_actions(self):
        actions = []
        for i in range(self.size):
            terms = []
            for j in range(self.size):
                if j != i:
                    coefficient = (-1 if self.parity[j] else 1) * pow(self.shift[i] - self.shift[j], -1, PRIME)
                    terms.append((self.unit(i, j), self.unit(j, i), coefficient))
            action = self.quadratic_action(terms)
            actions.append(action)
        return actions

    def centralizer_columns(self, degree, actions):
        for monomial in self.zero_weight_monomials(degree):
            column = {}
            for i, action in enumerate(actions):
                for pos, k in enumerate(monomial):
                    # Attach the action index only after superpolynomial multiplication.
                    product = self.multiply({monomial[:pos]: 1}, action[k])
                    product = self.multiply(product, {monomial[pos + 1:]: 1})
                    add_scaled(column, {(i,) + term: coeff for term, coeff in product.items()}, 1)
            yield column

    def centralizer_bound(self, degree, actions):
        image = Span()
        domain_dimension = 0
        for column in self.centralizer_columns(degree, actions):
            domain_dimension += 1
            image.add(column)
        return domain_dimension - len(image)

    def generators(self, top_degree):
        # (i, j, d) holds the coefficient of s^d in (mu + s E)^p_{ij}.
        power = {(i, i, 0): {(): 1} for i in range(self.size)}
        spans = [Span() for _ in range(top_degree + 1)]
        for p in range(1, self.size * top_degree + 1):
            next_power = defaultdict(dict)
            for (i, k, degree), polynomial in power.items():
                add_scaled(next_power[i, k, degree], polynomial, self.shift[k])
                if degree < top_degree:
                    for j in range(self.size):
                        coefficient = -1 if self.parity[j] else 1
                        entry = {(self.unit(k, j),): 1}
                        add_scaled(next_power[i, j, degree + 1], self.multiply(polynomial, entry), coefficient)
            power = {key: value for key, value in next_power.items() if value}
            for degree in range(1, min(p, top_degree) + 1):
                if p > self.size * degree:
                    continue
                trace = {}
                for i in range(self.size):
                    add_scaled(trace, power.get((i, i, degree), {}), -1 if self.parity[i] else 1)
                spans[degree].add(trace)
        return spans

    def dimensions(self, top_degree):
        generators = self.generators(top_degree)
        actions = self.quadratic_actions()
        algebras = [Span() for _ in range(top_degree + 1)]
        algebras[0].add({(): 1})
        for degree in range(1, top_degree + 1):
            for weight in range(1, degree + 1):
                for generator in generators[weight].pivots.values():
                    for lower in algebras[degree - weight].pivots.values():
                        algebras[degree].add(self.multiply(generator, lower))
            yield degree, len(algebras[degree]), self.centralizer_bound(degree, actions)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--even", type=int, default=2)
    parser.add_argument("--odd", type=int, default=1)
    parser.add_argument("--degree", type=int, default=5)
    parser.add_argument("--mu", type=int, nargs="+")
    args = parser.parse_args()
    size = args.even + args.odd
    if args.even < 0 or args.odd < 0 or size < 1 or args.degree < 1:
        parser.error("Require m,n >= 0, m+n >= 1, and positive degree.")
    shift = args.mu if args.mu is not None else [2 ** (i + 1) - 1 for i in range(size)]
    if len(shift) != size or len({value % PRIME for value in shift}) != size:
        parser.error("Provide m+n shift coordinates that are distinct modulo the prime.")
    print(f"gl({args.even}|{args.odd}), mu={shift}, prime={PRIME}", flush=True)
    print("degree   A lower bound   C upper bound   result", flush=True)
    for degree, lower, upper in Calculation(args.even, args.odd, shift).dimensions(args.degree):
        if lower > upper:
            raise ArithmeticError(f"Inconsistent bounds in degree {degree}.")
        result = "equality certified" if lower == upper else "gap"
        print(f"{degree:>6}{lower:>16}{upper:>16}   {result}", flush=True)


if __name__ == "__main__":
    main()
