#!/usr/bin/env python3
"""Generate the certificate files for the 3-qubit Clifford+CS completeness proof.

Usage (from the repository root):

    python3 scripts/cs3_certs.py            # regenerate Proof/CS3/Rules.lean and Proof/CS3/Certs/*.lean
    python3 scripts/cs3_certs.py --check    # also verify every derivation in Python before writing
    python3 scripts/cs3_certs.py --bench N L OUT.lean
                                            # write a benchmark file: a random derivation of N steps
                                            # on words of length about L (not part of the build)
    python3 scripts/cs3_certs.py --bench-local N L OUT.lean
                                            # the same, with each step near the previous one

Then rebuild with `lake build`. The script is deterministic: rerunning it on an unchanged
script gives byte-identical files.

What it does
------------
Words over the generators of CliffordCS(3) are lists of codes (as in Proof/CS3/Cert.lean):

    0 = i, 1..3 = K_0..K_2, 4..6 = S_0..S_2, 7 = CS01, 8 = CS12

The rules are the relations of Figure 2 (StatementCS3.lean, `Rel`), one instance per
constructor argument, in a fixed order (`BASE_RULES` below), followed by derived lemmas. A
derivation is a list of steps (position, rule, direction). It is written to Lean as a list of
natural numbers, one per step, with the cursor moves made relative (see Proof/CS3/Cert.lean for
the code), and checked by `Cert.check` with `decide +kernel`.

Derivations are found here by search (`bfs_derive`) or written by hand as rewrite scripts.
"""

import random
import sys
from collections import deque

# --------------------------------------------------------------------------------------
# Generators and the base rules (the relations of Figure 2, in the order of `Rel`)

I, K0, K1, K2, S0, S1, S2, A, B = range(9)  # A = CS01, B = CS12
K = [K0, K1, K2]
S = [S0, S1, S2]
NAMES = ["ι", "K₀", "K₁", "K₂", "S₀", "S₁", "S₂", "CS₀₁", "CS₁₂"]


def Xw(q):
    return [K[q], S[q], S[q], K[q], I]


CX01 = [K1, A, A, K1, I]
CX10 = [K0, A, A, K0, I]
CX12 = [K2, B, B, K2, I]
CX21 = [K1, B, B, K1, I]


def base_rules():
    """(Lean proof term, lhs, rhs) for each instance of each constructor of `Rel`."""
    R = []
    R.append(("Rel.c1", [I] * 4, []))
    for q in range(3):
        R.append((f"Rel.c2 {q}", [K[q], K[q]], [I] * 3))
    for q in range(3):
        R.append((f"Rel.c3 {q}", [S[q]] * 4, []))
    for q in range(3):
        R.append((f"Rel.c4 {q}", [S[q], K[q]] * 3, [I] * 3))
    R.append(("Rel.c5_01", [A] * 4, []))
    R.append(("Rel.c5_12", [B] * 4, []))
    R.append(("Rel.c6_01", [A, S0], [S0, A]))
    R.append(("Rel.c6_12", [B, S1], [S1, B]))
    R.append(("Rel.c7_01", [A, S1], [S1, A]))
    R.append(("Rel.c7_12", [B, S2], [S2, B]))
    R.append(("Rel.c8_01", Xw(0) + [A], [A] * 3 + Xw(0) + [S1]))
    R.append(("Rel.c8_12", Xw(1) + [B], [B] * 3 + Xw(1) + [S2]))
    R.append(("Rel.c9_01", Xw(1) + [A], [A] * 3 + Xw(1) + [S0]))
    R.append(("Rel.c9_12", Xw(2) + [B], [B] * 3 + Xw(2) + [S1]))
    R.append(("Rel.c10_01", [A, K0, A, K0, S0], [S0, K0, A, K0, A]))
    R.append(("Rel.c10_12", [B, K1, B, K1, S1], [S1, K1, B, K1, B]))
    R.append(("Rel.c11_01", [A, K1, A, K1, S1], [S1, K1, A, K1, A]))
    R.append(("Rel.c11_12", [B, K2, B, K2, S2], [S2, K2, B, K2, B]))
    R.append(("Rel.c12", [B, A], [A, B]))
    R.append(("Rel.c13", CX10 + CX01 + [B] + CX01 + CX10, CX12 + CX21 + [A] + CX21 + CX12))
    R.append(("Rel.c14", [B] + CX01 + [B, B, B] + CX01, [A] + CX21 + [A, A, A] + CX21))
    R.append(("Rel.c15", CX10 + CX01 + [B, B] + CX01 + CX10, CX01 + [B, B] + CX01 + [B, B]))
    R.append(("Rel.c16", [B, K1, B, K1, A, K1, A], [A, K1, A, K1, B, K1, B]))
    R.append(("Rel.c17", [B, K1, B, B, B, K1, A, K1, B], [A, K1, A, A, A, K1, B, K1, A]))
    gens = ["Gen.i"] + [f"(Gen.K {q})" for q in range(3)] + [f"(Gen.S {q})" for q in range(3)] \
        + ["Gen.CS01", "Gen.CS12"]
    for g in range(9):
        R.append((f"Rel.i_comm {gens[g]}", [I, g], [g, I]))
    for name, T in [("SS", (S, S)), ("KK", (K, K)), ("SK", (S, K))]:
        for q in range(3):
            for r in range(3):
                if q != r:
                    R.append((f"Rel.{name} {q} {r} (by decide)", [T[0][r], T[1][q]], [T[1][q], T[0][r]]))
    R.append(("Rel.CS01_S2", [A, S2], [S2, A]))
    R.append(("Rel.CS12_S0", [B, S0], [S0, B]))
    R.append(("Rel.CS01_K2", [A, K2], [K2, A]))
    R.append(("Rel.CS12_K0", [B, K0], [K0, B]))
    return R


BASE = base_rules()

# --------------------------------------------------------------------------------------
# Exact semantics (for checking in Python): matrices (1+i)^(-e) M with M over Z[i]

def gen_matrix(g):
    """(e, M) with M an 8x8 list of complex integers (Python complex with integer parts)."""
    def idx(b0, b1, b2):
        return 4 * b0 + 2 * b1 + b2
    M = [[0j] * 8 for _ in range(8)]
    e = 0
    for x in range(8):
        b = [(x >> 2) & 1, (x >> 1) & 1, x & 1]
        if g == I:
            M[x][x] = 1j
        elif g in S:
            q = S.index(g)
            M[x][x] = 1j if b[q] else 1
        elif g == A:
            M[x][x] = 1j if (b[0] and b[1]) else 1
        elif g == B:
            M[x][x] = 1j if (b[1] and b[2]) else 1
    if g in K:
        q = K.index(g)
        e = 1
        for x in range(8):
            b = [(x >> 2) & 1, (x >> 1) & 1, x & 1]
            for v in (0, 1):
                bb = list(b)
                bb[q] = v
                y = idx(*bb)
                M[x][y] = -1 if (b[q] and v) else 1
    return e, M


def matmul(X, Y):
    return [[sum(X[a][c] * Y[c][b] for c in range(8)) for b in range(8)] for a in range(8)]


def word_matrix(w):
    e, M = 0, [[1 if a == b else 0 for b in range(8)] for a in range(8)]
    for g in w:
        eg, G = gen_matrix(g)
        e, M = e + eg, matmul(M, G)
    return e, M


def same_operator(w, v):
    (e1, M1), (e2, M2) = word_matrix(w), word_matrix(v)
    g1 = (1 + 1j) ** e2
    g2 = (1 + 1j) ** e1
    return all(abs(g1 * M1[a][b] - g2 * M2[a][b]) < 1e-9 for a in range(8) for b in range(8))


# --------------------------------------------------------------------------------------
# Derivations

def apply_step(w, pos, rule, fwd, rules):
    lhs, rhs = rules[rule]
    a, b = (lhs, rhs) if fwd else (rhs, lhs)
    if w[pos:pos + len(a)] != a:
        raise ValueError(f"step does not apply: pos={pos} rule={rule} fwd={fwd}")
    return w[:pos] + b + w[pos + len(a):]


def replay(w, steps, rules):
    for pos, rule, fwd in steps:
        w = apply_step(w, pos, rule, fwd, rules)
    return w


def encode(steps, nrules):
    """Absolute (pos, rule, fwd) steps to the step codes of Cert.lean."""
    out, cur = [], 0
    for pos, rule, fwd in steps:
        d = pos - cur
        m = 2 * d if d >= 0 else 2 * (-d) - 1
        out.append(((m * nrules + rule) * 2) + (0 if fwd else 1))
        cur = pos
    return out


def neighbours(w, rules, maxlen):
    for r, (lhs, rhs) in enumerate(rules):
        for fwd, (a, b) in ((True, (lhs, rhs)), (False, (rhs, lhs))):
            if len(w) - len(a) + len(b) > maxlen:
                continue
            n = len(a)
            for p in range(len(w) - n + 1):
                if w[p:p + n] == a:
                    yield (p, r, fwd), w[:p] + b + w[p + n:]


def bfs_derive(w, v, rules, maxlen, limit=200000):
    """Shortest derivation from w to v through words of length <= maxlen (small cases only)."""
    w, v = tuple(w), tuple(v)
    prev = {w: None}
    q = deque([w])
    while q:
        u = q.popleft()
        if u == v:
            steps = []
            while prev[u] is not None:
                p, st = prev[u]
                steps.append(st)
                u = p
            return steps[::-1]
        for st, nu in neighbours(list(u), rules, maxlen):
            nu = tuple(nu)
            if nu not in prev:
                prev[nu] = (u, st)
                if len(prev) > limit:
                    raise RuntimeError("search limit reached")
                q.append(nu)
    raise RuntimeError("no derivation found")


# --------------------------------------------------------------------------------------
# Lean output

HEADER = "-- This file is generated by scripts/cs3_certs.py; do not edit it by hand.\n"


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def write_rules(path):
    lines = [HEADER, "import Proof.CS3.Cert", "",
             "/-!", "# Proof/CS3/Rules", "",
             "The relations of Figure 2 as bundled rules for the certificate checker, one instance per",
             "constructor argument, in the order used by `scripts/cs3_certs.py`.", "-/", "",
             "namespace CS3.Cert", "",
             "/-- The base rules. -/",
             "def baseRules : List VRule := ["]
    for k, (term, _, _) in enumerate(BASE):
        sep = "," if k + 1 < len(BASE) else ""
        lines.append(f"  ⟨_, _, ConGen.Rel.of _ _ ({term})⟩{sep}")
    lines.append("]")
    lines.append("")
    lines.append("/-- The coded rules, as a literal table. -/")
    lines.append("def baseCodes : List (List ℕ × List ℕ) := [")
    for k, (_, l, r) in enumerate(BASE):
        sep = "," if k + 1 < len(BASE) else ""
        lines.append(f"  ({lean_list(l)}, {lean_list(r)}){sep}")
    lines.append("]")
    lines.append("")
    lines.append("lemma baseRules_code : baseRules.map VRule.code = baseCodes := by decide +kernel")
    lines.append("")
    lines.append("end CS3.Cert")
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def lemma_text(name, doc, lhs, rhs, codes):
    return (f"/-- {doc} -/\n"
            f"theorem {name} : RelEquiv (dec {lean_list(lhs)}) (dec {lean_list(rhs)}) :=\n"
            f"  checkC baseRules baseRules_code {lean_list(codes)} _ _ (by decide +kernel)\n")


def demo_lemmas(check):
    """Small derived lemmas, found by search: `K_q⁸ = ε` and `ι` is central of order 4."""
    rules = [(l, r) for _, l, r in BASE]
    out = []
    for q in range(3):
        lhs, rhs = [K[q]] * 8, []
        steps = bfs_derive(lhs, rhs, rules, maxlen=12)
        if check:
            assert replay(lhs, steps, rules) == rhs and same_operator(lhs, rhs)
        out.append(lemma_text(f"K_pow_eight_{q}", f"`K_{q}⁸ = ε` ({len(steps)} steps).", lhs, rhs,
                              encode(steps, len(rules))))
    return out


def write_demo(path, check):
    body = [HEADER, "import Proof.CS3.Rules", "",
            "/-!", "# Proof/CS3/Certs/Basic", "",
            "First derived lemmas, checked by certificates.", "-/", "",
            "namespace CS3.Cert", ""]
    body += demo_lemmas(check)
    body += ["end CS3.Cert"]
    with open(path, "w") as f:
        f.write("\n".join(body) + "\n")


def write_bench(n, length, path, local=False):
    """A random derivation of n steps on words of length about `length`, for timing. With
    `local`, each step is near the previous one, as in derivations found by rewriting."""
    rng = random.Random(1)
    rules = [(l, r) for _, l, r in BASE]
    w0 = [rng.randrange(9) for _ in range(length)]
    w, steps = list(w0), []
    while len(steps) < n:
        r = rng.randrange(len(rules))
        fwd = rng.random() < 0.5
        a, b = rules[r] if fwd else rules[r][::-1]
        if not (length - 10 <= len(w) - len(a) + len(b) <= length + 10):
            continue
        ps = [p for p in range(len(w) - len(a) + 1) if w[p:p + len(a)] == a]
        if not ps:
            continue
        if local:
            cur = steps[-1][0] if steps else 0
            ps = [p for p in ps if abs(p - cur) <= 8]
            if not ps:
                continue
        p = rng.choice(ps)
        w = w[:p] + b + w[p + len(a):]
        steps.append((p, r, fwd))
    with open(path, "w") as f:
        f.write(HEADER + "import Proof.CS3.Rules\n\nnamespace CS3.Cert\n\n")
        f.write(f"theorem bench : RelEquiv (dec {lean_list(w0)}) (dec {lean_list(w)}) :=\n")
        f.write(f"  checkC baseRules baseRules_code {lean_list(encode(steps, len(rules)))} _ _ (by decide +kernel)\n\n")
        f.write("end CS3.Cert\n")


def main(argv):
    if len(argv) >= 1 and argv[0] in ("--bench", "--bench-local"):
        write_bench(int(argv[1]), int(argv[2]), argv[3], local=argv[0] == "--bench-local")
        return
    check = "--check" in argv
    write_rules("Proof/CS3/Rules.lean")
    write_demo("Proof/CS3/Certs/Basic.lean", check)


if __name__ == "__main__":
    main(sys.argv[1:])
