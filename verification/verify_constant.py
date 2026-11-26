from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import re


def log_bounds(t, terms):
    """Bound log(t) by the positive atanh series and its geometric tail."""
    x = (t - 1) / (t + 1)
    lower = 2 * sum((x**(2*j+1) / (2*j+1)
                     for j in range(terms)), Q())
    remainder = 2*x**(2*terms+1) / ((2*terms+1)*(1-x*x))
    return lower, lower + remainder


def certify(n, t, upper_bound, log_lower, log_upper):
    q = 1 + 1/(2*t)
    h = (1+1/t)/2
    beta = n - Q(n, 2)*q**(n-1)
    terms = sum((Q(comb(n-1, j), j)*q**(n-1-j)
                 * Q(-1, 2)**j*(1-t**(-j))
                 for j in range(1, n)), Q())
    gamma = 1 - h**n - Q(n, 2)*terms
    if beta < 0:
        log_lower, log_upper = log_upper, log_lower
    B_low = gamma + beta*log_lower
    B_up = gamma + beta*log_upper
    A = (1+1/t)**n
    D = upper_bound - A - B_up
    margin = D*D - 4*A*B_up
    if B_low <= 0 or D <= 0 or margin <= 0:
        raise ValueError(f"Failed to certify n={n}, t={t}, bound={upper_bound}")
    return B_low, B_up, D, margin


def seven_dimensional_certificate():
    t = Q(3391749, 524288)
    U = Q(4910992105193, 200000000000)
    N = 128
    lower, upper = log_bounds(t, N)
    z = upper * 10**18
    ell = Q((z.numerator+z.denominator-1)//z.denominator, 10**18)
    B_low, B_up, D, margin = certify(7, t, U, lower, ell)
    return {
        'status': 'PASS exact rational certificate',
        't': str(t), 'U': str(U), 'N': N,
        'log_upper': str(ell),
        'B_lower': str(B_low), 'B_upper': str(B_up),
        'D': str(D), 'D_squared_minus_4AB': str(margin),
    }


def table_certificates():
    table = Path(__file__).resolve().parents[1] / 'paper' / 'dimension-table.md'
    rows = re.findall(r'^\| (\d+) \| (\d+/\d+) \| (\d+\.\d+) \|',
                      table.read_text(encoding='utf-8'), re.MULTILINE)
    dimensions = [int(n) for n, _, _ in rows]
    if dimensions != [*range(2, 21), 32, 64]:
        raise ValueError(f"Unexpected dimension table rows: {dimensions}")

    terms = 64
    log2_lower, log2_upper = log_bounds(Q(2), terms)
    for dimension, parameter, bound in rows:
        t = Q(parameter)
        reduced = t
        power = 0
        while reduced >= 2:
            reduced /= 2
            power += 1
        lower, upper = log_bounds(reduced, terms)
        certify(int(dimension), t, Q(bound),
                lower + power*log2_lower, upper + power*log2_upper)

    return {
        'status': 'PASS exact rational certificates',
        'terms_per_log_series': terms,
        'bounds': {dimension: bound for dimension, _, bound in rows},
    }


if __name__ == '__main__':
    parser = ArgumentParser(description="Verify the R77 finite-dimensional bounds.")
    parser.add_argument('--table', action='store_true', help="verify all rows")
    args = parser.parse_args()
    results = table_certificates() if args.table else seven_dimensional_certificate()
    print(json.dumps(results, indent=2))
