"""Candidate explanations of the gate bit ().

For each gate w, a candidate is a grouping of gates by some feature. The score is the number of gates
that agree with the majority bit of their group ('majority-correct'). A candidate determines the bit
only if majority-correct = all gates, i.e. no group contains both bits. The site itself always
determines the bit trivially and is listed only as a reference.
Reads data/gate_local_scan.json and data/gate_local_sample.json written by gate_local.py.
"""
import os, json
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
PER = {8: 4, 29: 8, 400: 16}

CANDS = [
    ('flipped cell value at (t0, j0)', lambda e: e['cellval']),
    ('t0 mod 2', lambda e: e['t0'] % 2),
    ('t0 mod 16', lambda e: e['t0'] % 16),
    ('j0 mod 16', lambda e: e['j0'] % 16),
    ('d0 = t0 + j0 mod 16', lambda e: e['d0'] % 16),
    ('t0 - j0 mod 16', lambda e: (e['t0'] - e['j0']) % 16),
    ('trapping row tt mod 16', lambda e: e['tt'] % 16),
    ('left-front history D(t) from flip to trapping', lambda e: tuple(e.get('Dhist', ()))),
    ('incoming class', lambda e: tuple(e['inc'])),
    ('tb mod p (p = period of channel q)', lambda e: e['tb'] % PER[e['q']]),
    ('tb mod 32', lambda e: e['tb'] % 32),
    ('lock row t1 mod 16', lambda e: e['t1'] % 16),
    ('incoming class + tb mod p', lambda e: (tuple(e['inc']), e['tb'] % PER[e['q']])),
    ('incoming class + tb mod 2p', lambda e: (tuple(e['inc']), e['tb'] % (2 * PER[e['q']]))),
    ('incoming class + lock row t1 mod 16', lambda e: (tuple(e['inc']), e['t1'] % 16)),
    ('u alone', lambda e: e['u']),
    ('case (late / early same / early before)', lambda e: e['case']),
    ('local prediction of this report', lambda e: e['pred']),
    ('the flip site itself (reference)', lambda e: tuple(e['site'])),
]

def score(E, f):
    G = defaultdict(Counter)
    for e in E:
        G[f(e)][e['bit']] += 1
    maj = sum(max(v.values()) for v in G.values())
    mixed = sum(1 for v in G.values() if len(v) > 1)
    return maj, len(E), len(G), mixed

if __name__ == '__main__':
    out = []
    P = out.append
    P('Candidate explanations of the gate bit. .')
    P('Score = majority-correct / gates. "mixed" = groups containing both bit values.')
    P('A candidate determines the bit in the tested data only if mixed = 0.')
    res = {}
    for nm, fn in (('broader scan', 'gate_local_scan.json'), ('previous sample', 'gate_local_sample.json')):
        E = json.load(open(os.path.join(DATA, fn)))
        for w in (7, 28, 399):
            sub = [e for e in E if e['w'] == w]
            P(f'=== {nm}, gate {w}: {len(sub)} gates, bits {dict(sorted(Counter(e["bit"] for e in sub).items()))}')
            for cn, f in CANDS:
                maj, n, ng, mixed = score(sub, f)
                P(f'   {cn:48s} {maj:5d}/{n:<5d} groups {ng:5d} mixed {mixed:5d}')
                res[(nm, w, cn)] = (maj, n, mixed)
    txt = '\n'.join(out)
    open(os.path.join(DATA, 'candidate_rules.txt'), 'w').write(txt + '\n')
    print(txt)
