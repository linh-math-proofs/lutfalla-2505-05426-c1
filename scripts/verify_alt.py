#!/usr/bin/env python3
"""verify_alt.py -- self-contained certificate that Conjecture 1 of arXiv:2505.05426 is FALSE for w = LLR.

Claim. For the generalised ant w = LLR and the initial configuration C* below, the ant never leaves the strip
S = Z x {0,1,2,3} and visits every cell of S infinitely often; hence Rec = S, which is neither empty nor Z^2.

Step conventions (exactly as spec/PROBLEM_SPEC.md / Defs.lean): Dir 0=N,1=E,2=S,3=W with vectors
(0,1),(1,0),(0,-1),(-1,0); read k = c(pos); if w[k] = R then d := d+1 else d := d+3 (mod 4); c(pos) := k+1 mod 3;
pos := pos + vec(d).

C*: T = [1000,1012,2212,2020] (a 4-letter word = colours of rows y=0,1,2,3 of one column);
    x >= 3: c(x,y) = T[(x-2) mod 4][y];  x = 0,1,2: 0012, 2020, 1220;  x <= -1: c(x,y) = T[(-1-x) mod 4][3-y];
    every cell off rows 0..3 has colour 0; ant at (0,1) facing East.

Macro invariant C_j (j >= 0; n := j+1): ant at (0,0) facing South, strip colours
    x <= -11-8j : rotated fresh tail rot(T[(-1-x) mod 4])          (rot = reverse the 4-letter word: y -> 3-y)
    x  = -10-8j : F = 2112
    -9-8j..-3   : LB^(n-1) followed by LB[0..6]      LB[k] = rot(B[7-k])
    -2..2       : K = 2222 2102 2122 0200 0120
    3..10+8j    : B^n                                B = 2002 1222 1212 0010 0000 0100 0200 0120
    x  = 11+8j  : F = 2112
    x >= 12+8j  : fresh tail T[(x-2) mod 4]
and t_j = 353 + 716 j + 192 j (j-1).

What is checked (exit 0 iff all pass):
 PART 1 (direct simulation): from C* the ant reaches C_j exactly at t_j for j = 0..J_DIRECT, never leaves rows 0..3,
   and during [t_j, t_{j+1}) visits every cell of [-10-8j, 11+8j] x {0..3}.
 PART 2 (symbolic induction, all n >= N0): a symbolic tape with a FORMAL exponent n (any integer >= N0) represents C_n
   (tails, concrete segments, runs Block^(n+c)). A symbolic driver runs one macro period: concrete steps on a concrete
   window (peeling a copy off a run when the ant comes within one block of it, recording the constraint n+c >= 1),
   and SHIFT RULES that move the ant across a whole run in one move. A shift rule is certified by ONE concrete
   simulation on the padded tape X^q Z Y^p (moving left) or Y^p Z X^q (moving right), where Z is the block the ant
   is working in, X the untouched block ahead and Y the finished block behind: after tau steps the ant has the same
   (y,dir) and is shifted by exactly one block, the tape is exactly X^(q-1) Z Y^(p+1) (resp. Y^(p+1) Z X^(q-1)),
   every read cell lies at least one block inside the padding, and the ant stayed in rows 0..3. Before use, the
   actual window content is compared with the padded tape on the whole read window. Since the ant reads only its
   own cell, the rule then applies k = n+c-m times in a row (each application turns the next X into Z and the old Z
   into Y; later applications read only cells the previous ones produced or untouched X copies). The driver ends
   exactly at symbolic C_{j+1} (n = j+1 is the number of B copies in C_j; token comparison after normalisation),
   with zero absolute ant displacement (tracked symbolically), and elapsed time 384 n + 332 = 716 + 384 j,
   all recorded constraints holding for n >= N0. Coverage: every cell of the old range [-10-8j,11+8j] x {0..3} is
   visited (concrete flags; for run copies, masks computed from the rule's visited set, block by block).
 PART 3 (redundant): the symbolic run instantiated at n = N0, N0+1, N0+7, 60 equals a direct simulation at every
   checkpoint.  NEGATIVE CONTROLS: the script re-runs itself on three mutated inputs (one colour of C*, of the core,
   of the bulk block) and requires each to FAIL.
 PART 1 covers j <= J_DIRECT, PART 2 covers n = j+1 >= N0 with N0 <= J_DIRECT+1, so C_j -> C_{j+1} for every j >= 0.
"""
import sys

W_RULE = "LLR"
NCOL = 3
T = ["1000", "1012", "2212", "2020"]
B = ["2002", "1222", "1212", "0010", "0000", "0100", "0200", "0120"]
K = ["2222", "2102", "2122", "0200", "0120"]
F = "2112"
DVEC = [(0, 1), (1, 0), (0, -1), (-1, 0)]  # N E S W


def col(s):
    return tuple(int(ch) for ch in s)


def rot(c):
    return tuple(reversed(c))


MUTATE = sys.argv[1] if len(sys.argv) > 1 else ""
if MUTATE == "--mutate-core":      # negative control: one core colour of the invariant changed
    K = ["2222", "2102", "2112", "0200", "0120"]
if MUTATE == "--mutate-block":     # negative control: one colour of the bulk block changed
    B = ["2002", "1222", "1212", "0010", "0001", "0100", "0200", "0120"]
CSTAR_MID = ["0012", "2020", "1220"] if MUTATE != "--mutate-cstar" else ["0012", "2021", "1220"]
TC = [col(s) for s in T]
BC = [col(s) for s in B]
LBC = [rot(BC[7 - k]) for k in range(8)]
KC = [col(s) for s in K]
FC = col(F)


def turn(d, k):
    return (d + 1) % 4 if W_RULE[k] == "R" else (d + 3) % 4


FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)
    return cond


# ----------------------------------------------------------------------------------------------- PART 1
def cstar(x, y):
    if not 0 <= y <= 3:
        return 0
    if x >= 3:
        return TC[(x - 2) % 4][y]
    if x >= 0:
        return col(CSTAR_MID[x])[y]
    return TC[(-1 - x) % 4][3 - y]


def cj(j, x, y):
    if x <= -11 - 8 * j:
        return rot(TC[(-1 - x) % 4])[y]
    if x == -10 - 8 * j:
        return FC[y]
    if x <= -3:
        return rot(BC[(-2 - x) % 8])[y]
    if x <= 2:
        return KC[x + 2][y]
    if x <= 10 + 8 * j:
        return BC[(x - 3) % 8][y]
    if x == 11 + 8 * j:
        return FC[y]
    return TC[(x - 2) % 4][y]


def tj(j):
    return 353 + 716 * j + 192 * j * (j - 1)


def part1(JD):
    g = {}
    x, y, d = 0, 1, 1
    t = 0
    visited = set()
    for j in range(JD + 1):
        while t < tj(j):
            if not check(0 <= y <= 3, f"part1: ant left the strip at t={t}"):
                return False
            k = g.get((x, y), cstar(x, y))
            d = turn(d, k)
            g[(x, y)] = (k + 1) % NCOL
            visited.add((x, y))
            dx, dy = DVEC[d]
            x += dx
            y += dy
            t += 1
        # at t_j: compare with C_j on a window covering everything ever touched plus margin
        ok = (x, y, d) == (0, 0, 2)
        lo, hi = -10 - 8 * j - 12, 11 + 8 * j + 12
        bad = [(X, Y) for X in range(lo, hi + 1) for Y in range(4) if g.get((X, Y), cstar(X, Y)) != cj(j, X, Y)]
        touched_out = [p for p in g if not (lo <= p[0] <= hi and 0 <= p[1] <= 3)]
        if not check(ok and not bad and not touched_out, f"part1: C_{j} mismatch (ant {(x, y, d)}, {len(bad)} cells)"):
            return False
        if j >= 1:
            jj = j - 1
            miss = [(X, Y) for X in range(-10 - 8 * jj, 12 + 8 * jj) for Y in range(4) if (X, Y) not in visited]
            if not check(not miss, f"part1: macro period {jj} misses cells {miss[:5]}"):
                return False
        visited = set()
    print(f"PART 1 OK: C* reaches C_j at t_j for j = 0..{JD} (t up to {tj(JD)}), never leaves rows 0..3, "
          f"every cell of [-10-8j,11+8j]x{{0..3}} visited in each macro period j < {JD}.")
    return True


# ----------------------------------------------------------------------------------------------- PART 2
FULL = frozenset((c, y) for c in range(8) for y in range(4))


class Run:  # Block^(n + c), n formal (>= N0); mask = cells (c,y) of EVERY copy visited in this macro period
    def __init__(self, block, c, mask):
        self.block, self.c, self.mask = tuple(block), c, frozenset(mask)


class Tail:  # infinite fresh tail; side 'R': columns T[p],T[p+1],...; side 'L': rot(T[p]), rot(T[p+1]),... outward
    def __init__(self, side, p):
        self.side, self.p = side, p

    def pull(self):
        c = TC[self.p] if self.side == "R" else rot(TC[self.p])
        self.p = (self.p + 1) % 4
        return c


class Conc:  # concrete columns with per-cell visited flags (exempt cells counted as visited)
    def __init__(self, cols, flags):
        self.cols, self.flags = [list(c) for c in cols], [list(f) for f in flags]


CONSTR = []  # list of ints c meaning: need n + c >= 0 for all n >= N0, i.e. N0 >= -c


def need(c, why):
    CONSTR.append((c, why))


RULE_CACHE = {}
RULES_USED = {}


def certify(Y, Z, X, o, y, d, direction):
    """Certify one SHIFT RULE by a single concrete simulation.
    direction -1 (moving left):  tape X^q Z Y^p, boundary b0 = 8q (left edge of Z), ant at b0+o.
    direction +1 (moving right): tape Y^p Z X^q, boundary b0 = 8(p+1) (right edge of Z), ant at b0+o.
    Success iff at some time tau the ant is at b0+o+8*direction with the same (y,dir), the tape is exactly
    X^(q-1) Z Y^(p+1) (resp. Y^(p+1) Z X^(q-1)), every cell read lies at least one block inside the padding,
    and the ant stayed in rows 0..3.  Returns dict(tau, lo, hi, vis, tape0, b0) or None."""
    key = (Y, Z, X, o, y, d, direction)
    if key in RULE_CACHE:
        return RULE_CACHE[key]
    p = q = 6
    if direction < 0:
        tape0 = list(X) * q + [*Z] + list(Y) * p
        b0 = 8 * q
        target = list(X) * (q - 1) + [*Z] + list(Y) * (p + 1)
    else:
        tape0 = list(Y) * p + [*Z] + list(X) * q
        b0 = 8 * (p + 1)
        target = list(Y) * (p + 1) + [*Z] + list(X) * (q - 1)
    tape = [list(c) for c in tape0]
    target = [tuple(c) for c in target]
    a = b0 + o
    res = None
    if 8 <= a < len(tape) - 8:
        x, yy, dd = a, y, d
        lo = hi = a
        vis = set()
        for t in range(1, 600):
            if not (8 <= x < len(tape) - 8) or not (0 <= yy <= 3):
                break
            k = tape[x][yy]
            dd = turn(dd, k)
            tape[x][yy] = (k + 1) % NCOL
            vis.add((x - b0, yy))
            lo, hi = min(lo, x), max(hi, x)
            dx, dy = DVEC[dd]
            x += dx
            yy += dy
            if (x, yy, dd) == (a + 8 * direction, y, d) and [tuple(c) for c in tape] == target:
                res = dict(tau=t, lo=lo - a, hi=hi - a, vis=frozenset(vis), tape0=[tuple(c) for c in tape0], b0=b0)
                break
    RULE_CACHE[key] = res
    return res


class Sym:
    def __init__(self):
        # C_n with n formal: L = [TailL(2), F, LB^(n-1)]  W = LB[0..6] + K  R = [B^n, F, TailR(2)]
        self.L = [Tail("L", 2), Conc([FC], [[False] * 4]), Run(LBC, -1, frozenset())]
        self.R = [Run(BC, 0, frozenset()), Conc([FC], [[False] * 4]), Tail("R", 2)]
        self.W = [list(c) for c in (LBC[0:7] + KC)]
        self.Wf = [[False] * 4 for _ in self.W]
        self.i = 9  # x = 0
        self.y, self.d = 0, 2
        self.time = [0, 0]  # a*n + b
        self.dx = [0, 0]    # absolute x-displacement of the ant, a*n + b (PI fix G1 of audit S2f)
        self.steps = 0
        self.applications = 0

    # ---- pulling columns into the window
    def pull_left(self):
        s = self.L[-1]
        if isinstance(s, Conc):
            self.L.pop()
            self.W = s.cols + self.W
            self.Wf = s.flags + self.Wf
            self.i += len(s.cols)
        elif isinstance(s, Run):
            need(s.c - 1, "peel left")  # run must contain >= 1 copy: n + c >= 1
            s.c -= 1
            self.W = [list(c) for c in s.block] + self.W
            self.Wf = [[(cc, yy) in s.mask for yy in range(4)] for cc in range(8)] + self.Wf
            self.i += 8
        else:
            self.W = [list(s.pull())] + self.W
            self.Wf = [[True] * 4] + self.Wf  # fresh column outside the old range: exempt
            self.i += 1

    def pull_right(self):
        s = self.R[0]
        if isinstance(s, Conc):
            self.R.pop(0)
            self.W = self.W + s.cols
            self.Wf = self.Wf + s.flags
        elif isinstance(s, Run):
            need(s.c - 1, "peel right")
            s.c -= 1
            self.W = self.W + [list(c) for c in s.block]
            self.Wf = self.Wf + [[(cc, yy) in s.mask for yy in range(4)] for cc in range(8)]
        else:
            self.W = self.W + [list(s.pull())]
            self.Wf = self.Wf + [[True] * 4]

    # ---- pushing far columns out of the window (8 at a time, merging into an adjacent run of the same block)
    def push(self):
        # (a) re-absorb a block adjacent to a run that equals the run's block (the ant is not inside it)
        while len(self.W) >= 16 and self.i >= 24 and isinstance(self.L[-1], Run) and \
                tuple(tuple(c) for c in self.W[:8]) == self.L[-1].block:
            fl = self.Wf[:8]
            self.L[-1].c += 1
            self.L[-1].mask = self.L[-1].mask & frozenset((cc, yy) for cc in range(8) for yy in range(4) if fl[cc][yy])
            self.W, self.Wf = self.W[8:], self.Wf[8:]
            self.i -= 8
        while len(self.W) >= 16 and len(self.W) - self.i > 24 and isinstance(self.R[0], Run) and \
                tuple(tuple(c) for c in self.W[-8:]) == self.R[0].block:
            fl = self.Wf[-8:]
            self.R[0].c += 1
            self.R[0].mask = self.R[0].mask & frozenset((cc, yy) for cc in range(8) for yy in range(4) if fl[cc][yy])
            self.W, self.Wf = self.W[:-8], self.Wf[:-8]
        # (b) push far columns out
        M = 48
        while self.i > M:
            blk = tuple(tuple(c) for c in self.W[:8])
            fl = self.Wf[:8]
            mask = frozenset((cc, yy) for cc in range(8) for yy in range(4) if fl[cc][yy])
            s = self.L[-1]
            if isinstance(s, Run) and s.block == blk:
                s.c += 1
                s.mask = s.mask & mask
            elif isinstance(s, Conc):
                s.cols += [list(c) for c in blk]
                s.flags += [list(f) for f in fl]
            else:
                self.L.append(Conc(blk, fl))
            self.W, self.Wf = self.W[8:], self.Wf[8:]
            self.i -= 8
        while len(self.W) - self.i > M:
            blk = tuple(tuple(c) for c in self.W[-8:])
            fl = self.Wf[-8:]
            mask = frozenset((cc, yy) for cc in range(8) for yy in range(4) if fl[cc][yy])
            s = self.R[0]
            if isinstance(s, Run) and s.block == blk:
                s.c += 1
                s.mask = s.mask & mask
            elif isinstance(s, Conc):
                s.cols = [list(c) for c in blk] + s.cols
                s.flags = [list(f) for f in fl] + s.flags
            else:
                self.R.insert(0, Conc(blk, fl))
            self.W, self.Wf = self.W[:-8], self.Wf[:-8]

    # ---- shift rules
    def try_rule(self):
        # eager peeling: keep at least one full block between the ant and an adjacent symbolic run
        if isinstance(self.L[-1], Run) and self.i < 8:
            self.pull_left()
        if isinstance(self.R[0], Run) and len(self.W) - self.i <= 8:
            self.pull_right()
        for direction in (+1, -1):
            nW = len(self.W)
            if direction > 0:
                if not isinstance(self.R[0], Run):
                    continue
                run = self.R[0]
                X = run.block
                u = 0  # trailing copies of X in W (not containing the ant) are treated as part of the run
                while nW - 8 * (u + 1) > self.i and tuple(tuple(c) for c in self.W[nW - 8 * (u + 1):nW - 8 * u]) == X:
                    u += 1
                bnd = nW - 8 * u  # right edge of Z
                if bnd - 16 < 0:
                    continue
                Z = tuple(tuple(c) for c in self.W[bnd - 8:bnd])
                Y = tuple(tuple(c) for c in self.W[bnd - 16:bnd - 8])
            else:
                if not isinstance(self.L[-1], Run):
                    continue
                run = self.L[-1]
                X = run.block
                u = 0
                while 8 * (u + 1) <= self.i and tuple(tuple(c) for c in self.W[8 * u:8 * u + 8]) == X:
                    u += 1
                bnd = 8 * u  # left edge of Z
                if bnd + 16 > nW:
                    continue
                Z = tuple(tuple(c) for c in self.W[bnd:bnd + 8])
                Y = tuple(tuple(c) for c in self.W[bnd + 8:bnd + 16])
            o = self.i - bnd
            if not (-24 <= o <= 24) or Z == X or Y == Z:
                continue
            r = certify(Y, Z, X, o, self.y, self.d, direction)
            if r is None:
                continue
            lo, hi, a = r["lo"], r["hi"], r["b0"] + o
            ok = True
            for rel in range(lo, hi + 1):  # in-situ comparison of the whole read window
                wi = self.i + rel
                if 0 <= wi < nW:
                    if tuple(self.W[wi]) != r["tape0"][a + rel]:
                        ok = False
                        break
                elif (direction > 0 and wi < 0) or (direction < 0 and wi >= nW):
                    ok = False  # would read behind the window: not allowed
                    break
            if not ok:
                continue
            for _ in range(u):  # absorb the u pristine copies of X into the run (intersect visited masks)
                if direction > 0:
                    fl = self.Wf[-8:]
                    self.W, self.Wf = self.W[:-8], self.Wf[:-8]
                else:
                    fl = self.Wf[:8]
                    self.W, self.Wf = self.W[8:], self.Wf[8:]
                    self.i -= 8
                run.c += 1
                run.mask = run.mask & frozenset((cc, yy) for cc in range(8) for yy in range(4) if fl[cc][yy])
            self.apply(r, direction, run, Y, Z, X, o)
            return True
        return False

    def apply(self, r, direction, run, Y, Z, X, o):
        """Apply the certified rule k = (n + c) - m times (all but m copies of the run X^(n+c) are converted).
        Block frame of application 0: block 0 = Z, block -1,-2,... = X copies ahead, +1,+2,... = behind.
        During application i' a fixed block beta has relative index beta + i'."""
        tau, lo, hi, vis = r["tau"], r["lo"], r["hi"], r["vis"]
        if direction < 0:
            bidx = lambda rr: rr // 8                     # noqa: E731
        else:
            bidx = lambda rr: -(rr // 8) - 1              # noqa: E731
        byrel = {}
        for (rr, yy) in vis:
            byrel.setdefault(bidx(rr), set()).add((rr % 8, yy))
        rmin, rmax = min(byrel), max(byrel)
        # blocks needed ahead of the ant (X kept concretely) and behind it in the new window
        if direction < 0:
            m = max(-(o + lo), 0) // 8 + 2
            aa = max(max(o + hi, 0) // 8 + 1, rmax + 1)
        else:
            m = max(o + hi, 0) // 8 + 2
            aa = max(max(-(o + lo), 0) // 8 + 1, rmax + 1)
        e = max(-rmin, 1)
        c = run.c
        need(c - m - 1 - aa - e - 8, "rule application: enough copies for the concrete edges")
        prior = run.mask

        def cells_final_side(t):  # block beta = -k + t (t <= 0: X kept / Z, t >= 1: last-converted Y's)
            out = set(prior)
            for rho, cs in byrel.items():
                s_ = t - 1 - rho          # application k-1-s_ sees this block at relative index rho
                if s_ >= 0:
                    out |= cs
            return out

        def cells_first_side(t):  # block beta = -t, t >= 1 (first converted)
            out = set(prior)
            for rho, cs in byrel.items():
                if rho + t >= 0:          # application i' = rho + t
                    out |= cs
            return out

        steady = set(prior)
        for cs in byrel.values():
            steady |= cs
        # old window blocks beta >= 0 get visits from applications i' = rho - beta >= 0
        nW = len(self.W)
        oldW = Conc(self.W, self.Wf)
        nb_old = nW // 8
        for beta in range(0, nb_old + 1):
            for rho, cs in byrel.items():
                if rho - beta >= 0:
                    for (cc, yy) in cs:
                        if direction < 0:
                            idx = 8 * beta + cc
                        else:
                            idx = nW - 8 * (beta + 1) + cc
                        if 0 <= idx < nW:
                            oldW.flags[idx][yy] = True

        # by the rule (tape X^q Z Y^p -> X^(q-1) Z Y^(p+1)), the old Z block (beta = 0) now holds Y; nothing else
        # outside the converted blocks changed
        for cc in range(8):
            idx = cc if direction < 0 else nW - 8 + cc
            oldW.cols[idx] = list(Y[cc])

        def blockcols(blk, cells):
            return [list(cl) for cl in blk], [[(cc, yy) in cells for yy in range(4)] for cc in range(8)]

        # new window blocks, in the order of motion "ahead -> behind": X^m (t=-m..-1), Z (t=0), Y^aa (t=1..aa)
        seq = []
        for t in range(-m, 0):
            seq.append(blockcols(X, cells_final_side(t)))
        seq.append(blockcols(Z, cells_final_side(0)))
        for t in range(1, aa + 1):
            seq.append(blockcols(Y, cells_final_side(t)))
        first = [blockcols(Y, cells_first_side(t)) for t in range(e, 0, -1)]  # t=e..1 (ordered towards old W)
        runY = Run(Y, c - m - 1 - aa - e, frozenset(steady))
        newW, newWf = [], []
        if direction < 0:
            for cols, fl in seq:  # left -> right is ahead -> behind
                newW += cols
                newWf += fl
            firstc = Conc([], [])
            for cols, fl in first:
                firstc.cols += cols
                firstc.flags += fl
            self.L.pop()
            self.R = [runY, Conc(firstc.cols + oldW.cols, firstc.flags + oldW.flags)] + self.R
            self.W, self.Wf = newW, newWf
            self.i = 8 * m + o
        else:
            for cols, fl in reversed(seq):  # left -> right is behind -> ahead
                newW += cols
                newWf += fl
            firstc = Conc([], [])
            for cols, fl in reversed(first):
                firstc.cols += cols
                firstc.flags += fl
            self.R.pop(0)
            self.L = self.L + [Conc(oldW.cols + firstc.cols, oldW.flags + firstc.flags), runY]
            self.W, self.Wf = newW, newWf
            self.i = 8 * (aa + 1) + o
        self.time[0] += tau
        self.time[1] += (c - m) * tau
        self.dx[0] += 8 * direction
        self.dx[1] += 8 * direction * (c - m)
        self.applications += 1
        key = (direction, tau, lo, hi)
        RULES_USED[key] = RULES_USED.get(key, 0) + 1

    # ---- main loop: run until the elapsed time equals 384 n + 332 symbolically (checked at the end)
    def step(self):
        while self.i < 0 or self.i >= len(self.W):
            if self.i < 0:
                self.pull_left()
            else:
                self.pull_right()
        if not (0 <= self.y <= 3):
            check(False, "part2: ant left the strip")
            raise SystemExit(1)
        k = self.W[self.i][self.y]
        self.d = turn(self.d, k)
        self.W[self.i][self.y] = (k + 1) % NCOL
        self.Wf[self.i][self.y] = True
        dx, dy = DVEC[self.d]
        self.i += dx
        self.y += dy
        self.dx[1] += dx
        self.time[1] += 1
        self.steps += 1


def normalise(L, W, Wf, i, y, d, R):
    """Token list: ('T',side,p) / ('R',block,c) / ('C',col) / ('A',y,d) (ant marker before its column).
    Concrete columns are merged into adjacent runs of the same block (block-aligned), fresh columns next to a
    tail are absorbed into it, adjacent runs of equal blocks are added."""
    toks = []
    for s in L:
        if isinstance(s, Tail):
            toks.append(["T", s.side, s.p])
        elif isinstance(s, Run):
            toks.append(["R", s.block, s.c])
        else:
            toks += [["C", tuple(c)] for c in s.cols]
    for k, c in enumerate(W):
        if k == i:
            toks.append(["A", y, d])
        toks.append(["C", tuple(c)])
    for s in R:
        if isinstance(s, Tail):
            toks.append(["T", s.side, s.p])
        elif isinstance(s, Run):
            toks.append(["R", s.block, s.c])
        else:
            toks += [["C", tuple(c)] for c in s.cols]
    changed = True
    while changed:
        changed = False
        # absorb fresh columns into tails
        if len(toks) >= 2 and toks[0][0] == "T" and toks[1][0] == "C":
            p = toks[0][2]
            pm = (p - 1) % 4
            if toks[1][1] == rot(TC[pm]):
                toks[0][2] = pm
                del toks[1]
                changed = True
                continue
        if len(toks) >= 2 and toks[-1][0] == "T" and toks[-2][0] == "C":
            p = toks[-1][2]
            pm = (p - 1) % 4
            if toks[-2][1] == TC[pm]:
                toks[-1][2] = pm
                del toks[-2]
                changed = True
                continue
        for k, tk in enumerate(toks):
            if tk[0] != "R":
                continue
            blk = tk[1]
            # merge 8 concrete columns on the right
            if k + 8 < len(toks) + 0 and all(toks[k + 1 + u][0] == "C" for u in range(8)) and \
                    tuple(toks[k + 1 + u][1] for u in range(8)) == blk:
                del toks[k + 1:k + 9]
                tk[2] += 1
                changed = True
                break
            if k >= 8 and all(toks[k - 8 + u][0] == "C" for u in range(8)) and \
                    tuple(toks[k - 8 + u][1] for u in range(8)) == blk:
                del toks[k - 8:k]
                tk[2] += 1
                changed = True
                break
            if k + 1 < len(toks) and toks[k + 1][0] == "R" and toks[k + 1][1] == blk:
                tk[2] += toks[k + 1][2]
                del toks[k + 1]
                changed = True
                break
    return [tuple(t) for t in toks]


def part2():
    s = Sym()
    # target C_{n+1}: L = TailL(2), F, LB^n ; W = LB[0..6] + K with ant at x=0 ; R = B^(n+1), F, TailR(2)
    t = Sym()
    t.L[-1].c = 0
    t.R[0].c = 1
    target = normalise(t.L, t.W, t.Wf, t.i, t.y, t.d, t.R)
    MAXSTEPS = 200000
    while True:
        if s.steps > MAXSTEPS:
            check(False, "part2: no return to C_{n+1}")
            return None
        if not s.try_rule():
            s.step()
            s.push()
        # stop condition: elapsed time equals 384 n + 332 symbolically -> compare state
        if s.time == [384, 332]:
            break
        if s.time[0] > 384 or (s.time[0] == 384 and s.time[1] > 332):
            check(False, f"part2: elapsed time overshoots 384n+332: {s.time}")
            return None
    end = normalise(s.L, s.W, s.Wf, s.i, s.y, s.d, s.R)
    check(end == target, "part2: state after one macro period is not C_{n+1}")
    check(s.dx == [0, 0], f"part2: absolute ant displacement over the macro period is {s.dx} (a*n+b), not 0")
    if end != target:
        print("END   ", [t[0] + (str(t[2]) if t[0] in 'RT' else '') for t in end][:80])
        print("TARGET", [t[0] + (str(t[2]) if t[0] in 'RT' else '') for t in target][:80])
    # coverage: every cell that was in the old range (non-exempt) must have been visited
    unvisited = 0
    for seg in s.L + s.R:
        if isinstance(seg, Conc):
            unvisited += sum(1 for f in seg.flags for b in f if not b)
        elif isinstance(seg, Run):
            unvisited += 32 - len(seg.mask & FULL)
    unvisited += sum(1 for f in s.Wf for b in f if not b)
    check(unvisited == 0, f"part2: {unvisited} cell classes of the old range not certified visited")
    N0 = max(0, max(-c for c, _ in CONSTR))
    N0 = max(N0, 1)
    print(f"PART 2: symbolic macro period from C_n: {s.steps} concrete steps, {s.applications} shift-rule "
          f"applications ({len(RULE_CACHE)} certification attempts, {sum(1 for v in RULE_CACHE.values() if v)} certified), "
          f"elapsed time {s.time[0]} n + {s.time[1]} (expected 384 n + 332 = 716 + 384 j), "
          f"end state == C_(j+1) (n = j+1 copies of B in C_j): {end == target}, absolute ant displacement {s.dx[0]} n + {s.dx[1]} (must be 0), uncovered cells: {unvisited}, constraints need n >= {N0}.")
    for (dr, tau, lo, hi), cnt in sorted(RULES_USED.items()):
        print(f"   shift rule: direction {'+8' if dr > 0 else '-8'}, tau = {tau}, read window [{lo},{hi}] rel. ant, used {cnt}x")
    return N0


# ----------------------------------------------------------------------------------------------- PART 3
def part3(N0, ns):
    """Redundant cross-check: replay the symbolic driver and, after every shift-rule application, instantiate the
    formal exponent n with concrete values and compare the whole represented strip (and the ant) with a direct
    simulation from C_(n-1) of the same length a*n + b."""
    for NN in ns:
        j = NN - 1
        s = Sym()
        g = {}
        st = [0, 0, 2, 0]  # x, y, d, t

        def gt_until(T):
            x, y, d, t = st
            while t < T:
                k = g.get((x, y), cj(j, x, y))
                d = turn(d, k)
                g[(x, y)] = (k + 1) % NCOL
                dx, dy = DVEC[d]
                x, y, t = x + dx, y + dy, t + 1
            st[:] = [x, y, d, t]

        def expand():
            cols = []
            for seg in s.L:
                if isinstance(seg, Run):
                    cols += list(seg.block) * (NN + seg.c)
                elif isinstance(seg, Conc):
                    cols += [tuple(c) for c in seg.cols]
            ia = len(cols) + s.i
            cols += [tuple(c) for c in s.W]
            for seg in s.R:
                if isinstance(seg, Run):
                    cols += list(seg.block) * (NN + seg.c)
                elif isinstance(seg, Conc):
                    cols += [tuple(c) for c in seg.cols]
            return cols, ia

        checks = 0
        while s.time != [384, 332]:
            a = s.applications
            if not s.try_rule():
                s.step()
                s.push()
            if s.applications > a or s.time == [384, 332]:
                gt_until(s.time[0] * NN + s.time[1])
                cols, ia = expand()
                xs = st[0] - ia
                bad = sum(1 for q, c in enumerate(cols) for y in range(4) if g.get((xs + q, y), cj(j, xs + q, y)) != c[y])
                checks += 1
                if not check(bad == 0 and (st[1], st[2]) == (s.y, s.d), f"part3: n={NN} mismatch after application {s.applications}"):
                    return False
        print(f"PART 3 OK: n = {NN}: symbolic state instantiated at n matches direct simulation at all {checks} checkpoints")
    return True


def main():
    N0 = part2()
    if N0 is None:
        print("RESULT: FAIL")
        return 1
    JD = max(N0 + 3, 12)  # direct simulation up to j = JD covers n = j+1 <= JD+1, overlapping the symbolic range
    part1(JD)
    part3(N0, [N0, N0 + 1, N0 + 7, 60])
    if FAIL:
        print("RESULT: FAIL", len(FAIL), "failures")
        return 1
    if not MUTATE:
        import subprocess
        for mut in ("--mutate-cstar", "--mutate-core", "--mutate-block"):
            pr = subprocess.run([sys.executable, __file__, mut], capture_output=True, text=True, timeout=600)
            last = pr.stdout.strip().splitlines()[-1] if pr.stdout.strip() else ""
            print(f"NEGATIVE CONTROL {mut}: exit code {pr.returncode} (must be non-zero): {last[:100]}")
            if pr.returncode == 0:
                print("RESULT: FAIL (a mutated configuration passed)")
                return 1
    print(f"RESULT: PASS. C* -> C_0 at t=353; C_j -> C_(j+1) for all j (direct for j <= {JD}, symbolic for j >= {N0 - 1});"
          " the ant never leaves Z x {0..3} and visits every cell of [-10-8j,11+8j] x {0..3} in macro period j."
          " Hence Rec = Z x {0,1,2,3}: Conjecture 1 fails for w = LLR.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
