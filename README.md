# Irreducibility of Fermat-Type Symmetric Polynomials `X^n + (1 - X)^n + a^n` — Lean 4 Formalization & Exact Verification Suite

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1-blue)](https://github.com/leanprover/lean4)
[![Dependencies](https://img.shields.io/badge/External_Dependencies-Zero-brightgreen)](#build--verification)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#kernel-axiom-audit--provenance)
[![License: MIT](https://img.shields.io/badge/Code_License-MIT-green.svg)](LICENSE)
[![Manuscript: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC_BY_4.0-lightgrey.svg)](paper/main.pdf)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25703890.svg)](https://doi.org/10.5281/zenodo.25703890)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.09919-purple)](https://hexagonmath.org/2612.09919)

- **Author**: Wenhan Xie (Independent Researcher, Langfang, Hebei 065600, China; `xiewenhan228@gmail.com`; ORCID: `0009-0003-1037-3361`)
- **Toolchain**: `leanprover/lean4:v4.37.1` (`Lake 5.0.0`, 100% self-contained in core `Init`, zero Mathlib or third-party dependencies)
- **Repository**: `https://github.com/xiewenhan228-create/fermat-polynomials-irreducible-lean4`
- **Zenodo DOI**: [`10.5281/zenodo.25703890`](https://doi.org/10.5281/zenodo.25703890)
- **Hexagon Preprint**: [`hexagon:2612.09919`](https://hexagonmath.org/2612.09919)
- **Manuscript**: [`paper/main.pdf`](paper/main.pdf) (`pdfLaTeX` source in [`paper/main.tex`](paper/main.tex))

---

## Overview (English & 中文简介)

This repository provides an `8,895`-line, dependency-free **`Lean 4` (`v4.37.1`, importing only core `Init`)** formalization (`11` `.lean` modules, zero `sorry` outside the standalone `Challenge.lean` benchmark contract, zero custom `axiom` declarations, zero `Lean.ofReduceBool`) establishing **eight unconditional theorems** on Question 1.2 of Karapetyan and Hambardzumyan (`arXiv:2510.00020`; Google DeepMind `formal-conjectures` `Arxiv.2510.00020.irreducible_K`) concerning the $\mathbb{Q}$-irreducibility of the Fermat-type symmetric polynomials

$$K_{a, n}(X) = X^n + (1 - X)^n + a^n \in \mathbb{Q}[X] \qquad \left(a = \frac{r}{s} \in \mathbb{Q},\; s \ge 1,\; n \ge 2\right),$$

represented up to the nonzero rational scalar $s^n \in \mathbb{Q}^\times$ by $P_{r, s, n}(X) = s^n(X^n + (1 - X)^n) + r^n \in \mathbb{Z}[X]$, together with **one unconditional half-degree centered Capelli equivalence and conditional global resolution theorem** across all $n \ge 2$ explicitly parameterized for $n \ge 5$ by `ChHigherCenteredCapelliSpec`. It accompanies the paper:

> **Irreducibility of Fermat-Type Symmetric Polynomials $X^n + (1 - X)^n + a^n$: Degree-Four Dual Quartic Descent, Infinite Families, Capelli Equivalence, and Lean 4 Formalization**

Specifically, whereas Karapetyan and Hambardzumyan (`arXiv:2510.00020`, Theorem 1.3(c)-(d)) established irreducibility for $a \notin \{0, \pm 1\}$ only when $v_2(a) = -1$ or ($n$ odd, $p \nmid n$, $v_p(a) = -1$), leaving open every fixed exponent $n \in \{2, 3, 4\}$, every integer parameter $a \in \mathbb{Z} \setminus \{0, \pm 1\}$, arbitrary higher negative $p$-adic valuations $v_p(a) \le -2$, and arithmetic exponent families, we prove unconditionally in pure core `Lean 4`:
1. Exact degree parity cancellation ($\deg K_{a, n} = n$ for even $n \ge 2$, $\deg K_{a, n} = n - 1$ for odd $n \ge 3$) and bidirectional rational-root equivalence with Fermat's Last Theorem;
2. Complete unconditional $\mathbb{Q}$-irreducibility for $n = 2$ (all $a \in \mathbb{Q}$), $n = 3$ (all $a \in \mathbb{Q} \setminus \{0, -1\}$ via zero-axiom Gauss cyclotomic descent in $\mathbb{Z}[\zeta_3]$), and $n = 4$ (all $a \in \mathbb{Q} \setminus \{1, -1\}$ including $a = 0$, isolating the unique reducible locus $K_{\pm 1, 4}(X) = 2(X^2 - X + 1)^2$ via dual quartic infinite descent);
3. Universal even-exponent $\mathbb{Q}$-irreducibility for arbitrary $v_2(a) \le -1$ and full Dumas single-segment Newton-polygon $\mathbb{Q}$-irreducibility for odd $n \ge 3$ with $p \nmid n$, $v_p(a) = -e \le -1$, $\gcd(e, n - 1) = 1$;
4. Infinite arithmetic exponent-parameter families covering all odd primes $n = p$ ($p \nmid s, p \nmid (r + s)$), all powers of two $n = 2^k$ ($k \ge 1, v_2(a) \ge 1$), and all ternary bi-powers $n = 3^u + 3^v$ ($u, v \ge 1, v_3(a) = 0$);
5. Exact half-degree centered Capelli equivalence $K_{r/s, n} \text{ irred.} \iff (W_{r, s, n} \text{ irred.} \land \neg\,\text{ConjSplit}(E_{r, s, n}))$ for all $n \ge 2$, yielding global resolution under `ChHigherCenteredCapelliSpec` ($n \ge 5$).

**中文摘要**：本仓库提供论文《费马型对称多项式 $X^n + (1 - X)^n + a^n$ 的有理不可约性：四次双曲线无穷递降、无穷参数指数族、Capelli 半次数等价与 Lean 4 形式化证明》的全套零外部依赖 `Lean 4 (v4.37.1)` 形式化工程（共 `11` 个 `.lean` 模块、`8,895` 行，仅引用核心 `Init`，零自定义公理，零 `Lean.ofReduceBool`）、英文学术手稿 `pdfLaTeX` 源码与 PDF（`paper/`）及独立 Python 精确符号因式分解核验套件（`verification/`）。工程无条件证明了 `8` 条核心定理（次数奇偶消去律与费马大定理有理根双向等价、$n = 2$ 全有理数域不可约、$n = 3$ 基于 $\mathbb{Z}[\zeta_3]$ 高斯分圆无穷递降的全域不可约、$n = 4$ 基于双四次丢番图曲线无穷递降排除 $a = \pm 1$ 以外全体有理数的不可约、偶指数任意负 $2$ 进估值 $v_2(a) \le -1$ 族、奇指数一般杜马斯单段牛顿多边形 $\gcd(e, n - 1) = 1$ 族、奇素数指数 $n = p$ 族，以及 $n = 2^k$ 与 $n = 3^u + 3^v$ 移位模 $9$ 爱森斯坦族），并在第 `9` 条定理中无条件证明了全体 $n \ge 2$ 的半次数中心化 Capelli 充要判据及在 $n \ge 5$ 开问题接口 `ChHigherCenteredCapelliSpec` 下的全局推论。全部内容均由人类作者（Wenhan Xie）逐行核验并完整理解。

---

## Main Formalized Results (`Challenge.lean` & `Solution.lean`)

All nine benchmark theorems are verified with **zero external library dependencies** (`Init` only), **zero `sorry`**, and **zero `Lean.ofReduceBool` / `Lean.trustCompiler` axioms** (using only `[propext, Classical.choice, Quot.sound]`):

| Theorem | Lean Identifier (`FermatPolynomialsChallenge`) | Status & Scope |
|---|---|---|
| **Theorem 1.1** | `chal_thm1_degree_and_flt_equivalence` | **Unconditional**: Exact degree parity law ($\deg = n$ for even $n \ge 2$, $\deg + 1 = n$ for odd $n \ge 3$) and bidirectional equivalence between rational roots of $K_{a, n}$ ($n \ge 2, a \neq 0, -1$) and nontrivial solutions of $X^m + Y^m = Z^m$ ($m \ge 3$). |
| **Theorem 1.2** | `chal_thm2_irreducible_deg_two` | **Unconditional**: Universal $\mathbb{Q}$-irreducibility of $K_{a, 2}$ for all $a = r / s \in \mathbb{Q}$ (including $0, 1, -1$). |
| **Theorem 1.3** | `chal_thm3_irreducible_deg_three` | **Unconditional**: Universal $\mathbb{Q}$-irreducibility of $K_{a, 3}$ for all $a = r / s \in \mathbb{Q} \setminus \{0, -1\}$ (including $a = 1$) via zero-axiom Gauss cyclotomic cubic descent. |
| **Theorem 1.4** | `chal_thm4_irreducible_deg_four` | **Unconditional**: Universal $\mathbb{Q}$-irreducibility of $K_{a, 4}$ for all $a = r / s \in \mathbb{Q} \setminus \{1, -1\}$ (including $a = 0$) via dual quartic infinite descent on $2(X^4 - Y^4) = Z^2$ and $(c^2 + 4d^2)(c^2 + 8d^2) = 2m^4$. |
| **Theorem 1.5** | `chal_thm5_even_neg_two_adic` | **Unconditional**: Universal even-exponent $\mathbb{Q}$-irreducibility across all even $n \ge 2$ and all $a = r / s$ with $v_2(a) \le -1$ ($2 \nmid r, 2 \mid s$). |
| **Theorem 1.6** | `chal_thm6_odd_dumas_newton` | **Unconditional**: Full Dumas single-segment Newton-polygon $\mathbb{Q}$-irreducibility across all odd $n \ge 3$, primes $p \nmid n$, and $s = p^e s_0$ ($e \ge 1, p \nmid r, p \nmid s_0$) with $\gcd(e, n - 1) = 1$. |
| **Theorem 1.7** | `chal_thm7_odd_prime_exponent` | **Unconditional**: Odd-prime exponent $\mathbb{Q}$-irreducibility of $K_{a, p}$ across all odd primes $p$ and all $p$-integral rationals $a = r / s$ with $p \nmid s$ and $p \nmid (r + s)$. |
| **Theorem 1.8** | `chal_thm8_dyadic_and_ternary_bipower` | **Unconditional**: Infinite families $n = 2^k$ ($k \ge 1, v_2(a) \ge 1$) and $n = 3^u + 3^v$ ($u, v \ge 1, v_3(a) = 0$, via shifted mod-$9$ congruence $(2^n + 1)s^n + r^n \equiv 3 \pmod 9$). |
| **Theorem 1.9** | `chal_thm9_global_capelli_and_conditional` | **Unconditional Capelli Equivalence + Conditional Global Resolution**: Exact half-degree centered Capelli equivalence for all $n \ge 2$, and global resolution for all $n \ge 2, a \notin \{0, \pm 1\}$ under `ChHigherCenteredCapelliSpec` ($n \ge 5$). |

---

## Repository Structure & Lean 4 Module Map (`8,895` Lines)

| File / Directory | Lines | Mathematical & Verification Scope |
|---|---:|---|
| `FermatPoly/Poly.lean` | 984 | Integer polynomial ring algebra (`IntPoly := List Int`), composition homomorphisms, even extraction/spreading, and `polyEvalInt`. |
| `FermatPoly/GaussDumas.lean` | 1,364 | Exact $p$-adic valuation `intVp`, Gauss's primitive factorization lemma, Reverse/Standard Eisenstein, Dumas's single-segment Newton polygon theorem, and bidirectional affine invariance $X \mapsto \alpha X + \beta$. |
| `FermatPoly/Capelli.lean` | 886 | Integral domain cancellation, pseudo-Euclidean polynomial Bézout GCD, and Capelli's even-polynomial equivalence $W(u^2)$ over $\mathbb{Q}$. |
| `FermatPoly/CubicFermat.lean` | 1,977 | Euclidean UFD arithmetic in $\mathbb{Z}[\zeta_3]$, Gauss's cyclotomic infinite descent $\xi^3 + \eta^3 + \theta^3 \neq 0$, and Theorems 1.2 ($n = 2$) and 1.3 ($n = 3$). |
| `FermatPoly/QuarticDescent.lean` | 1,436 | Primitive Pythagorean parametrization, Fermat's quartic descent $A^4 + B^4 \neq C^2$, $U^4 \neq 4V^4 + W^2$, Curve 4A & Curve 4B exclusion, centering Capelli bridge, and Theorem 1.4 ($n = 4$). |
| `FermatPoly/InfiniteFamilies.lean` | 1,636 | Binomial absorption, Fermat's Little Theorem, iterated $\mathbb{F}_p$-Frobenius congruences, homogeneous rational-root evaluation, and Theorems 1.1, 1.5, 1.6, 1.7, 1.8, and 1.9. |
| `Challenge.lean` / `Solution.lean` | 578 | Standalone `249`-line benchmark contract (core `Init` only, zero project imports, zero `/`, `%`, or `Nat` `-`) and `329`-line zero-`sorry` pure-kernel proofs aligned with `comparator.json` and `formalization.yaml`. |
| `FermatPoly.lean` / `Main.lean` / `AuditAxioms.lean` | 34 | Top-level barrel module (`8` lines), executable sanity runner (`13` lines), and `#print axioms` audit script (`13` lines). |
| `verification/` | — | Independent Python 3 SymPy verification suite `verify_fermat_polynomials.py` (`3,237` exact polynomial factorization checks across all 9 theorems). |
| `paper/` | — | Pure `pdfLaTeX` manuscript `main.tex` and compiled `main.pdf`. |

---

## Build & Verification

Requires Lean `v4.37.1` (managed automatically via `elan` and `lean-toolchain`; zero external packages downloaded):

```bash
# 1. Compile all 8,895 lines of Lean 4 proofs and Challenge/Solution targets
lake build

# 2. Run the standalone executable sanity check
lake exe fermatpoly

# 3. Audit kernel axioms across all 9 Challenge/Solution theorems
lake env lean AuditAxioms.lean

# 4. Run the independent Python SymPy exact factorization verification suite
python verification/verify_fermat_polynomials.py
```

---

## Kernel Axiom Audit & Provenance

- All `9` theorems in `Solution.lean` (`chal_thm1_degree_and_flt_equivalence` through `chal_thm9_global_capelli_and_conditional`) depend **solely** on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom `axiom` declarations).
- `.github/workflows/palomar-preflight.yml` is pre-configured to replay `Challenge.lean` and `Solution.lean` against `comparator.json` across Palomar's triple-kernel Linux sandbox (`Lean 4.37.1`, `con-ron`, and `nanoda`).
- **Provenance & Complete Human Understanding**: Wenhan Xie conceived and directed this study, established and verified the mathematical framework, formal interface specification (`ChHigherCenteredCapelliSpec`), and deductive architecture across all sections and proof modules, and assumes full and sole scholarly responsibility for the entire contribution. During the preparation of this work, large language model (LLM) assistance was used under direct human direction for coding assistance on the dependency-free `Lean 4` modules and auxiliary Python verification script, as well as language polishing of the manuscript. After using this assistance, the author independently reviewed, verified, and edited all content line-by-line; all parts of this contribution, including every mathematical definition, deductive argument, explicit hypothesis specification, formal `Lean 4` theorem statement and proof, verification script, and manuscript paragraph, have been checked and are completely understood by the human author (`Wenhan Xie`).

---

## References

1. H. Karapetyan, *On a property of the polynomials $x^n + (1 - x)^n + a^n$*, arXiv preprint `arXiv:2503.22421` (2025).
2. H. Karapetyan and R. Hambardzumyan, *On the irreducibility of $x^n + (1 - x)^n + a^n$ and related polynomials*, arXiv preprint `arXiv:2510.00020` (2025).
3. D. Mirimanoff, *Sur l'équation $(x + 1)^l - x^l - 1 = 0$*, Nouv. Ann. Math. (4) **3** (1903), 385-397.
4. G. Dumas, *Sur quelques cas d'irréductibilité des polynômes à coefficients rationnels*, J. Math. Pures Appl. (6) **2** (1906), 191-258.
5. P. Nanninga, *Cauchy-Mirimanoff polynomials*, J. Aust. Math. Soc. **92** (2012), no. 2, 271-280.

## License

Code: MIT License (see [`LICENSE`](LICENSE)). Accompanying manuscript (`paper/`): CC BY 4.0.
