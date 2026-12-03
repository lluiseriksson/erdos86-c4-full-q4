# Certified Full-$Q_4$ Edge Flag-Algebra Bound for Erdős Problem #86 ($\pi_e(C_4) \le 0.59558316 < 1489/2500$)

[![Verify Certificate & Lean 4](https://github.com/lluiseriksson/erdos86-c4-full-q4/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/erdos86-c4-full-q4/actions/workflows/ci.yml)

Exact rational, AST-audited zero-float flag-algebra certificate and Lean 4.31.0 structural formalization establishing a new unconditional upper bound on **Erdős Problem #86** (Erdős 1984, \$100 prize problem on the 4-cycle edge Turán density $\pi_e(C_4)$ in the $n$-dimensional hypercube $Q_n$):

| Historical Bound | Method | Upper Bound on $\pi_e(C_4)$ | Gap Remaining to Erdős's $1/2$ |
| :--- | :--- | :---: | :---: |
| Chung (1992) | Analytic counting | $0.62284$ | $0.12284$ |
| Thomason–Wagner (2009) | Analytic counting | $0.62256$ | $0.12256$ |
| Balogh–Hu–Lidický–Liu (2014) | $Q_3$ edge flag algebras | $0.60680$ | $0.10680$ |
| Baber (2012) | Partially defined $Q_4$ (grey edges) | $0.60318$ | $0.10318$ |
| Eriksson (Nov 30, 2026, `zenodo.24731530`) | Glued partial $Q_4$ ($W_{\text{glued}}$, 20 edges) | $0.59913035$ ($< 3/5$) | $0.09913$ |
| **This Work (Full $Q_4$, Exact Rational)** | **Two-Tier Opposite-Face Pigeonhole Full-$Q_4$ + $(0,2)$ Block** | **$\dfrac{952{,}933{,}058{,}431}{1{,}600{,}000{,}000{,}000} \approx 0.59558316 < \dfrac{1489}{2500}$** | **$0.09558$ ($7.36\%$ of Baber's gap / $3.58\%$ past Nov 2026 closed!)** |

## Core Structural Method

Evaluating a structured $Q_4$-level edge flag-algebra functional directly on **completely colored 32-edge $Q_4$'s** (eliminating both Baber's grey-edge relaxation and the 20-edge glued partial cube), we combine:
1. **$Q_3$-level orthogonal blocks** (`(0,1)` dim 2; `(1,2)` type 0 dim 8, type 1 dim 7),
2. **A genuine $Q_4$-level $(0,2)$ Gram block** (`15 × 15` over all 15 $C_4$-free rooted $Q_2$-flags, averaged over all $16 \times 24 = 384$ orthogonal rooted-$Q_2$ pairs), whose entrywise linear envelope $(Q_{02})_{a,b} \le \frac{1}{2}(w_a + w_b)$ (`120` integer checks) collapses **identically** into a per-facet $Q_3$ average $\frac{1}{8}\sum_{f \in \mathcal{F}(Q_4)} \bar{w}(H_4|_f)$ with zero support restriction needed, and
3. **Support-restricted full labeled-type $Q_2 \to Q_3$ Gram blocks** (`5` $C_4$-free $Q_2$ types, dims `29, 59, 67, 21, 90`, `8,809` integer envelope checks) coupled with our **Two-Tier Opposite-Face Pigeonhole Reduction** ($|\mathcal{S}_{\mathrm{flag}}| = 36 \subsetneq |\mathcal{S}_{\mathrm{enum}}| = 45 \subsetneq |\mathcal{H}_e(Q_3)| = 99$):
   - **Case 1:** Exhaustive exact-integer certification of all `2,102,206` Case-1 representatives (covering all `3,801,298` brute-force canonical-bottom valid opposite-pair triples modulo $\mathrm{Aut}(Q_3) \times \mathbb{Z}_2$) with common denominator $L_4 D^2 = 384 \cdot 10^{12}$ (`max = 0.59558312`).
   - **Case 2:** Analytic certification of the entire no-opposite-pair complement ($m_f + m_e \le 4, k \ge 4$, $M_{\mathrm{out}} = 0.49373474 < 1/2$) via **15 exact `Fraction` linear inequalities** (`max = 952,933,058,431 / 1,600,000,000,000 = 0.59558316` at `(4, 0, 4)`).

## Repository Layout

- `certs/cert_erdos86_c4_q4.json` (`82,863 B`, SHA-256 `9a660dc910095a54951744b4bd642f104ae95f4ccba965f7ec6aefabf793a560`): Exact $D = 10^6$ Gram-factored rational certificate.
- `verify/verify_zero_float.py`: Pure Python 3 stdlib verifier with AST zero-float self-audit (`float_literals=0, float_names=0`), exact integer arithmetic (`L_4 = 384`), checking all `99` $Q_3$ classes, `120 + 8,809 = 8,929` integer envelope entries, `15/15` tail inequalities, and all `2,102,206` Case-1 representatives (~62s).
- `verify/verify_cross_and_invariance.py`: Separate pure-stdlib zero-float `Fraction` cross-verifier checking Burnside/orbit $Q_3$ counts (`99` classes, `2,902` valid, `6` $C_4$ masks), Erdős's alternate-layer $1/2$ coloring on $Q_5$ and $Q_6$ (asserting positive shifts), `50/50` exact $\mathrm{Aut}(Q_4)$ invariance, `200/200` random tail sanity checks, and non-circular Case-1 orbit-sum completeness (`3,801,298` brute-force canonical-bottom valid triples) (~3.2s).
- `Erdos86C4/`: Lean 4.31.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only, 12 theorems including `closed_walk4_at_most_two_dirs`, `q02_envelope_avg`, `per_face_q2_envelope`, `two_tier_universal_q4_bound`, and `certified_erdos86_record_comparisons`).
- `CheckAxioms.lean`: Axiom audit printing axioms for all 12 core Lean 4 theorems.

## Quick Verification

```bash
python3 verify/verify_zero_float.py
python3 verify/verify_cross_and_invariance.py
lake build && lake env lean CheckAxioms.lean
```

## Author & License

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **License:** MIT License (see `LICENSE`)
