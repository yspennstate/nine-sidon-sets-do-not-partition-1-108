#!/usr/bin/env python3
import os
"""
Strict structural, typographic, and mathematical verifier for paper/main.tex.
"""
import re, sys

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper", "main.tex"), "r", encoding="utf-8") as f:
    tex = f.read()

# 1. Check ASCII-only (safe for pdflatex without inputenc issues)
non_ascii = [(i + 1, ch) for i, ch in enumerate(tex) if ord(ch) >= 128]
assert not non_ascii, f"Non-ASCII characters found: {non_ascii[:10]}"
print("[PASS] paper/main.tex is pure 7-bit ASCII (pdflatex-safe).")

# 2. Check no meta-language in body before Acknowledgments
ack_pos = tex.find(r"\section*{Acknowledgments}")
assert ack_pos != -1, "Missing Acknowledgments section"
body = tex[:ack_pos]
for bad in ["codex", "gemini", "claude", "agent", "audit", "draft", "triage", "seat"]:
    m = re.search(r"\b" + bad + r"\b", body, re.I)
    assert not m, f"Prohibited meta-word '{bad}' in body at pos {m.start()}: {body[m.start()-30:m.end()+30]!r}"
print("[PASS] Zero meta-language about agents, audits, or drafts in paper body.")

# 3. Check balanced environments (ignoring verbatim bodies)
stripped = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
envs = re.findall(r"\\(begin|end)\{([^}]+)\}", stripped)
stack = []
for kind, name in envs:
    if kind == "begin":
        stack.append(name)
    else:
        assert stack and stack[-1] == name, f"Mismatched env: end{{{name}}} vs stack {stack}"
        stack.pop()
assert not stack, f"Unclosed environments: {stack}"
print(f"[PASS] All {len(envs)//2} LaTeX environments balanced.")

# 4. Check balanced braces outside verbatim and escaped braces \{ \}
no_esc_braces = re.sub(r"\\[{}\\]", "", stripped)
depth = 0
for idx, ch in enumerate(no_esc_braces):
    if ch == "{":
        depth += 1
    elif ch == "}":
        depth -= 1
        assert depth >= 0, f"Extra closing brace at pos {idx}"
assert depth == 0, f"Unclosed braces: depth={depth}"
print("[PASS] All braces balanced.")

# 5. Check display math \[ \] and inline $ $
disp = re.findall(r"\\\[|\\\]", stripped)
assert len(disp) % 2 == 0 and all(disp[2*i] == r"\[" and disp[2*i+1] == r"\]" for i in range(len(disp)//2))
no_esc_dollar = re.sub(r"\\\$", "", stripped)
assert no_esc_dollar.count("$") % 2 == 0, "Unbalanced $ signs"
print("[PASS] Display and inline math delimiters balanced.")

# 6. Check all citations and labels
bibitems = set(re.findall(r"\\bibitem\{([^}]+)\}", tex))
cited = set()
for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
    for key in grp.split(","):
        cited.add(key.strip())
missing_bib = cited - bibitems
unused_bib = bibitems - cited
assert not missing_bib, f"Undefined citations: {missing_bib}"
assert not unused_bib, f"Unused bibitems: {unused_bib}"
print(f"[PASS] All {len(bibitems)} bibliography keys defined and cited (zero undefined/unused).")

labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
missing_lbl = refs - labels
assert not missing_lbl, f"Undefined labels referenced: {missing_lbl}"
print(f"[PASS] All {len(refs)} referenced labels defined.")

# 7. Extract and verify A, B, and witness sets S1..S5 directly from paper/main.tex
def w(x): return max(45 - x, 0, x - 64)
def is_sidon(S):
    sums = set()
    for i in range(len(S)):
        for j in range(i, len(S)):
            s = S[i] + S[j]
            if s in sums: return False
            sums.add(s)
    return True

def extract_set(name):
    m = re.search(rf"{re.escape(name)}\s*&=\s*\\\{{([0-9,\s]+)\\\}}", tex)
    assert m, f"Could not extract set {name} from main.tex"
    return [int(x.strip()) for x in m.group(1).split(",")]

A = extract_set("A")
B = extract_set("B")
assert len(A) == 13 and len(B) == 13 and is_sidon(A) and is_sidon(B)
assert sum(w(x) for x in A) == 321 and sum(w(x) for x in B) == 321
assert sorted(109 - x for x in A) == [x + 1 for x in B]
assert sorted(109 - x for x in B) == [x + 1 for x in A]
assert sorted(set(A) & set(B)) == [1, 107]
assert sorted(set(A) & set(x + 1 for x in A)) == [9]
assert not (set(A) & set(x + 1 for x in B))
assert sorted(set(B) & set(x + 1 for x in A)) == [38, 71]
assert sorted(set(B) & set(x + 1 for x in B)) == [100]
assert sorted(set(x + 1 for x in A) & set(x + 1 for x in B)) == [2, 108]
print("[PASS] Sets A and B in paper/main.tex verified (Sidon, weight 321, reflections, intersections).")

wits = [extract_set(f"S_{i}") for i in range(1, 6)]
used = set()
tot_sav_241 = 0
tot_sav_240 = 0
for idx, S in enumerate(wits, 1):
    assert len(S) == 12 and min(S) >= 1 and max(S) <= 108 and is_sidon(S)
    assert not (used & set(S)), f"Witness S_{idx} overlaps previous"
    used |= set(S)
    ws = sum(w(x) for x in S)
    tot_sav_241 += 241 - ws
    tot_sav_240 += 240 - ws
assert tot_sav_241 == 188 and tot_sav_240 == 183
print("[PASS] Witness clique S_1..S_5 in paper/main.tex verified (5 disjoint 12-element Sidon sets, savings 188 at T=241 and 183 at T=240).")

# 8. Check no broken accents like \'i
assert r"\'i" not in tex, "Found dotted \\'i instead of \\'\\i"
print("[PASS] Accent check passed.")
