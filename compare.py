"""Three comparisons.  Nothing here is part of the proof; it shows that the search does real work.

  python compare.py OUT_DIR           1, 2 and 3 for 8 helpers, about 3 minutes
  python compare.py OUT_DIR --big     3 for the 9 helpers of the theorem, about 3 minutes

1. False claims: Lean must refuse to believe that the search says something it does not say.
2. Sets with a known answer: 92 sets that can be finished with three more helpers.  Each one is
   checked here in plain Python first.  The search must never say "no" to them.  And 21 of these sets
   with one needed number taken away.
3. Counts: how many sets the search looks at and how many it drops.  They have to be equal to the
   counts of the C++ program of https://github.com/AiProphet13/60-bit-lower-bound-17
   (task3-double-lilypad/prep/crosscheck/b2_ns_two_dd5.out.txt and real16/main/MERGED.txt), which was
   written earlier and shares no code with the Lean search.

OUT_DIR as for run_search.py.
"""
import argparse
import itertools
import os
import random
import subprocess
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_search as rs  # noqa: E402

CPP = {8: (32, 297358, 17918490, 10039308), 9: (48, 8684434, 688406185, 270851533)}
LIM = 10**18
G = [[1000000007, 1000000012, 2000000014], [1000000000039, 1000000000044], [2**58 - 1, 2**58 + 2]]
T = [t for g in G for t in g]
KNOWN = [8, 64, 128, 2**14, 2**28, 2**29, 2**58, 1, 7, 25, 39, 125, 1000, 10**6, 10**9, 10**12]


# ---------------------------------------------------------------- sets with a known answer
def one(a, b):
    """all results of one instruction with a and b"""
    r = {a + b, a * b, abs(a - b)}
    if a % b == 0:
        r.add(a // b)
    if b % a == 0:
        r.add(b // a)
    return {v for v in r if 1 <= v <= LIM}


def close(s):
    s = set(s)
    while True:
        new = {v for a in s for b in s for v in one(a, b)} & set(T) - s
        if not new:
            return s
        s |= new


def finishes(k, helpers):
    """can the helpers be made one after the other, and are all targets there in the end?"""
    s = set(k)
    for h in helpers:
        if h in s:
            continue
        if not any(h in one(a, b) for a in s for b in s):
            return False
        s = close(s | {h})
    return set(T) <= close(s)


def split(rng, z):
    """two numbers that give z with one instruction"""
    for _ in range(50):
        o = rng.choice("+-*/")
        if o == "+" and z > 2:
            b = rng.randint(1, min(z - 1, 5000))
            return b, z - b
        if o == "-":
            b = rng.randint(1, 5000)
            return z + b, b
        if o == "*":
            d = [x for x in range(2, 3000) if z % x == 0]
            if d:
                b = rng.choice(d)
                return b, z // b
        if o == "/":
            b = rng.randint(2, 50)
            return (z * b, b) if z * b <= LIM else (z + b, b)
    return z + 1, 1


def partner(rng, t, a=None):
    """a helper z and an operand a with: z and a give t"""
    for _ in range(50):
        o = rng.choice("+-r*/")
        x = a if a is not None else rng.randint(1, 3000)
        if o == "+" and x < t:
            return t - x, x
        if o == "-":
            return t + x, x
        if o == "r" and x > t:
            return x - t, x
        if o == "*" and x > 1 and t % x == 0:
            return t // x, x
        if o == "/" and x > 1 and t * x <= LIM:
            return t * x, x
    return t + (a or 1), a or 1


BETWEEN = [{v for a in g for u in T if u not in g for v in one(a, u)} for g in G]
BETWEEN = sorted((BETWEEN[0] & BETWEEN[1]) | (BETWEEN[0] & BETWEEN[2]) | (BETWEEN[1] & BETWEEN[2]))


def make(rng, kind):
    """a set and three helpers that finish it"""
    order = [0, 1, 2]
    rng.shuffle(order)
    i, j, l = order
    t = [rng.choice(g) for g in G]
    k = {3, 5}

    def plain(g):
        z, a = partner(rng, t[g])
        k.update((a,) + split(rng, z))
        return z
    if kind == "A":                         # three helpers that have nothing to do with each other
        return k, [plain(i), plain(j), plain(l)]
    if kind == "B":                         # the second one is made from the first one
        z1 = plain(i)
        z2, a = partner(rng, t[j])
        k.update((a, rng.choice([x for x in (abs(z1 - z2), z1 + z2) if 0 < x <= LIM])))
        return k, [z1, z2, plain(l)]
    if kind == "C":                         # ... or from a target that the first one gave
        z1 = plain(i)
        z2, a = partner(rng, t[j])
        u = rng.choice(G[i])
        k.update((a, rng.choice([x for x in (abs(u - z2), u + z2) if 0 < x <= LIM])))
        return k, [z1, z2, plain(l)]
    if kind == "D":                         # a helper that works together with a target of another group
        z1 = plain(i)
        z2, _ = partner(rng, t[j], t[i])
        k.update(split(rng, z2))
        return k, [z1, z2, plain(l)]
    if kind == "E":                         # half the sum and half the difference of two targets
        while (t[i] + t[j]) % 2:
            t = [rng.choice(g) for g in G]
        h, z = (t[i] + t[j]) // 2, abs(t[i] - t[j]) // 2
        k.update(split(rng, h) + split(rng, z))
        return k, [h, z, plain(l)]
    if kind == "F":                         # twice a half
        g, v = rng.choice([(0, 500000006), (1, 500000000022), (2, 144115188075855873)])
        k.update(split(rng, v))
        r = [x for x in range(3) if x != g]
        return k, [v, plain(r[0]), plain(r[1])]
    z = rng.choice(BETWEEN)                 # G: one number between the targets of two groups
    h, _ = partner(rng, t[i], z)
    k.update(split(rng, h) + split(rng, z))
    return k, [h, z, plain(rng.choice(range(3)))]


def sets():
    """(kind, set): kind X3 can be finished with three helpers, kind X- is a control"""
    rng = random.Random(1723)
    out = []
    for kind in "ABCDEFG":
        n = 0
        while n < 12:
            k, hs = make(rng, kind)
            if not all(1 <= x <= LIM for x in k) or not finishes(k, hs) or set(T) <= close(k):
                continue
            out.append((kind + "3", k))
            n += 1
            if n % 4 == 0:
                out.append((kind + "-", k - {rng.choice(sorted(k - {3, 5}))}))
    for s in itertools.combinations(KNOWN, 3):   # the known 23-instruction program without 3 helpers
        k = {3, 5} | (set(KNOWN) - set(s))
        if not set(T) & close(k) and any(finishes(k, p) for p in itertools.permutations(s)):
            out.append(("P3", k))
    return out


# ---------------------------------------------------------------- running the Lean programs
def build(L):
    rs.build(L)
    for f in ("Compare.lean",):
        (L.out / f).write_bytes((rs.HERE / f).read_bytes())
    exe = "compare.exe" if rs.WINDOWS else "compare"
    L.do([L.tool("lean"), "-o", "Compare.olean", "-c", "Compare.c", "Compare.lean"], "Compare.log")
    L.do([L.tool("leanc"), "-c", "-O3", "-DNDEBUG", "-o", "Compare.o", "Compare.c"], "Compare.cc.log")
    L.do([L.tool("leanc"), "-O3", "-o", exe, "Compare.o", "Search.o", "DoubleLilyPad.o"], "compare.link.log")
    return L.out / exe


def pool(L, jobs, threads):
    """run all commands, some at a time; returns their outputs"""
    logs = ["compare-%03d.log" % i for i in range(len(jobs))]
    wait, running = list(zip(jobs, logs)), []
    while wait or running:
        while wait and len(running) < threads:
            cmd, log = wait.pop(0)
            running.append((L.start(cmd, log), log))
        for p, log in running:
            if p.poll() not in (None, 0):
                rs.fail("%s\n%s" % (log, L.text(log)[:1000]))
        running = [(p, log) for p, log in running if p.poll() is None]
        time.sleep(0.02)
    return [L.text(log) for log in logs]


def false_claims(L):
    k = sorted(({3, 5} | set(KNOWN)) - {7, 8, 10**12})
    if not any(finishes(k, p) for p in itertools.permutations([7, 8, 10**12])):
        rs.fail("the example for the false claims cannot be finished")
    wrong = ["fast %s = false" % k, "run 8 32 3 = false"]
    (L.out / "False.lean").write_bytes(("import Run\nopen Search17\n" + "".join(
        "example : %s := by native_decide\n" % w for w in wrong)).encode())
    p = L.start([L.tool("lean"), "--load-dynlib=" + str(L.out / rs.LIBRARY), "False.lean"], "False.log")
    p.wait(timeout=600)
    refused = L.text("False.log").count("evaluated that the proposition")
    if p.returncode == 0 or refused != len(wrong):
        rs.fail("a false claim was not refused:\n" + L.text("False.log")[:1500])
    print("1. false claims given to Lean: %d, all refused" % len(wrong), flush=True)


def known_answers(L, exe, threads):
    s = sets()
    (L.out / "sets.txt").write_bytes("".join(
        kind + " " + " ".join(map(str, sorted(k))) + "\n" for kind, k in s).encode())
    got = "".join(pool(L, [[exe, "sets", "sets.txt", len(s), i] for i in range(len(s))], threads))
    a = [x.split()[1:] for x in got.splitlines() if x.startswith("set ")]
    good = [x for x in a if x[0][1] == "3"]
    controls = [x for x in a if x[0][1] == "-"]
    if len(a) != len(s) or any(x[1] != "true" for x in good):
        rs.fail("the search says no to a set that can be finished")
    print("2. sets that can be finished: %d, all \"maybe\"; controls: %d, of them \"no\": %d"
          % (len(good), len(controls), sum(x[1] == "false" for x in controls)), flush=True)


def counts(L, exe, helpers, threads):
    parts, *cpp = CPP[helpers]
    out = pool(L, [[exe, "tally", helpers, parts, i] for i in range(parts)], threads)
    rows = [[int(x) for x in o.split()[1:]] for o in out if o.startswith("tally ")]
    if len(rows) != parts:
        rs.fail("a part is missing")
    s = [sum(c) for c in zip(*rows)]
    print("3. counts with %d helpers               Lean          C++" % helpers)
    for name, x, y in zip(("sets on the last level", "one helper further", "dropped by rule S1"), s, cpp):
        print("   %-24s %15s %12s" % (name, format(x, ","), format(y, ",")))
    print("   quick tests %s, exact test needed for %s of them, solutions %d"
          % (format(s[3], ","), format(s[4], ","), s[5]), flush=True)
    if s[:3] != cpp or s[5]:
        rs.fail("the counts are different")


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("out", metavar="OUT_DIR")
    a.add_argument("--big", action="store_true")
    a.add_argument("--threads", type=int, default=min(6, os.cpu_count() or 1))
    a.add_argument("--lean", help="path of the lean program")
    a = a.parse_args()
    t0 = time.time()
    L = rs.prepare(a.out, a.lean)
    exe = build(L)
    if a.big:
        counts(L, exe, 9, a.threads)
    else:
        false_claims(L)
        known_answers(L, exe, a.threads)
        counts(L, exe, 8, a.threads)
    print("ALL EQUAL, %.0f s" % (time.time() - t0))


if __name__ == "__main__":
    try:
        main()
    except subprocess.TimeoutExpired as e:
        rs.fail(str(e))
