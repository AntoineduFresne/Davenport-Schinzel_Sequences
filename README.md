# Davenport–Schinzel sequences in Lean 4

[![Proof check](https://github.com/AntoineduFresne/Davenport-Schinzel_Sequences/actions/workflows/proof-check.yml/badge.svg?branch=main)](https://github.com/AntoineduFresne/Davenport-Schinzel_Sequences/actions/workflows/proof-check.yml)

This repository contains a formalisation, written in Lean 4 with the library Mathlib, of the elementary theory of Davenport–Schinzel sequences.

This was my final project for the course *Formalizing Analysis of Algorithms* at ETH Zurich, in the autumn semester of 2025. I later updated it to Lean 4.31.0.

A manuscript on this formalisation is published on aiXiv as [aiXiv:2612.13746](https://aixiv.online/abs/2612.13746), and [a copy](Davenport_Schinzel_Sequences_Manuscript.pdf) is in this repository. The manuscript is under the CC BY 4.0 licence, and the code is under the Apache License 2.0.

## What is proved

Let $N_s(n)$ be the greatest length of a sequence on at most $n$ symbols that has no two equal consecutive terms and no alternating subsequence *a b a b …* of length $s$. This is the convention of [Klazar](https://kam.mff.cuni.cz/~klazar/maxleng.pdf). Most authors say that such sequences have order $s-2$.

- The theorem `General_Bound` says that $N_s(n) \le \lfloor (s-1)/2 \rfloor \cdot n(n-1) + 1$ for every $s \ge 1$.
- The theorems `Comp1`, `Comp2`, `Comp3` and `Comp4` say that $N_1(n) = 0$, $N_2(n) = 1$, $N_3(n) = n$ and $N_4(n) = 2n-1$ for every $n \ge 1$.
- Two further theorems say that $N_s(n)$ does not depend on the alphabet (`Longest_DS_func_type_independence`) and that an executable function computes it (`Longest_DS_func_eq_Longest_DS_func_b`).

## What is not proved

Klazar's bound for $s = 5$, which is the case of order 3, is stated as `Bound5` but not proved. Its proof and the proofs of three auxiliary statements are replaced by `sorry`. None of the theorems above depends on them. The manuscript counts one more such statement, which was proved afterwards.

## Checking the proofs

With `git` and [`elan`](https://github.com/leanprover/elan) installed, the following commands check the proofs. The third one downloads the compiled files of Mathlib.

```bash
git clone https://github.com/AntoineduFresne/Davenport-Schinzel_Sequences
cd Davenport-Schinzel_Sequences
lake exe cache get
lake build
```

The build succeeds and reports the four declarations that use `sorry`. The theorems listed above rest only on the three standard axioms of Lean. GitHub repeats this check after every change, and the badge at the top of this page shows the latest result. The badge covers the theorems of the manuscript, and not Klazar's bound.

## Report

The [project report](Formalization_Davenport_Schinzel_sequences_Report.pdf) presents the project. Its seventh section describes how I used AI models.
