module

@[expose] public section

/-!
# Irreducibility of Fermat-Type Symmetric Polynomials `X^n + (1 - X)^n + a^n` (`Challenge.lean`)

Self-contained Challenge specification (core Lean 4 `Init` only; zero internal or external
imports; zero division, modulo, or natural-number subtraction) for Question 1.2 of Karapetyan
and Hambardzumyan (`arXiv:2510.00020`, DeepMind `formal-conjectures`
`Arxiv.2510.00020.irreducible_K`) on the rational irreducibility of
`K_{a, n}(X) = X^n + (1 - X)^n + a^n` (`a = r / s`, `s >= 1`, `n >= 2`), represented identically
up to the nonzero rational unit `s^n` by
`P_{r, s, n}(X) = s^n (X^n + (1 - X)^n) + r^n ∈ ℤ[X]`:

1. **Eight unconditional theorems** (`chal_thm1_degree_and_flt_equivalence` through
   `chal_thm8_dyadic_and_ternary_bipower`): exact degree parity cancellation law and bidirectional
   rational-root equivalence with Fermat's Last Theorem, universal unconditional `ℚ`-irreducibility
   for `n = 2` (all `a ∈ ℚ`), `n = 3` (all `a ∈ ℚ \ {0, -1}` via zero-axiom Gauss cyclotomic
   cubic descent), and `n = 4` (all `a ∈ ℚ \ {1, -1}` via dual quartic infinite descent),
   universal even-exponent irreducibility for arbitrary `v_2(a) <= -1`, full Dumas single-segment
   Newton-polygon irreducibility for odd exponents, odd-prime exponent irreducibility across
   `p`-integral parameters (`p ∤ s`, `p ∤ (r + s)`), and dyadic `n = 2^k` (`v_2(a) >= 1`) plus
   ternary bi-power `n = 3^u + 3^v` (`u, v >= 1`, `v_3(a) = 0`) infinite families.
2. **One global Capelli equivalence and conditional resolution theorem**
   (`chal_thm9_global_capelli_and_conditional`), proving unconditionally across all `n >= 2` the
   exact half-degree centered Capelli equivalence and deriving global resolution across all
   `n >= 2`, `a ∈ ℚ \ {0, 1, -1}` under `ChHigherCenteredCapelliSpec` (`n >= 5`).
-/

namespace FermatPolynomialsChallenge

abbrev ChPoly := List Int

def chCoeff : ChPoly → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => chCoeff cs k

def ChPolyEq (P Q : ChPoly) : Prop :=
  ∀ k : Nat, chCoeff P k = chCoeff Q k

def chTrim : ChPoly → ChPoly
  | [] => []
  | c :: cs =>
    match chTrim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

def chDegAux : ChPoly → Nat
  | [] => 0
  | [_] => 0
  | _ :: y :: ys => chDegAux (y :: ys) + 1

def chDeg (P : ChPoly) : Nat :=
  chDegAux (chTrim P)

def chAdd : ChPoly → ChPoly → ChPoly
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: chAdd ps qs

def chScale (a : Int) : ChPoly → ChPoly
  | [] => []
  | p :: ps => (a * p) :: chScale a ps

def chMul : ChPoly → ChPoly → ChPoly
  | [], _ => []
  | p :: ps, qs => chAdd (chScale p qs) (0 :: chMul ps qs)

def chPowPoly (P : ChPoly) : Nat → ChPoly
  | 0 => [1]
  | n + 1 => chMul P (chPowPoly P n)

def chNatPow (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * chNatPow b n

def chIntPow (z : Int) : Nat → Int
  | 0 => 1
  | n + 1 => z * chIntPow z n

/-- Negated-indeterminate polynomial `P(-X)`. -/
def chNegVarAux : Bool → ChPoly → ChPoly
  | _, [] => []
  | false, c :: cs => c :: chNegVarAux true cs
  | true, c :: cs => (-c) :: chNegVarAux false cs

def chNegVar (P : ChPoly) : ChPoly :=
  chNegVarAux false P

/-- Extract even-degree coefficients `[c_0, c_2, c_4, ...]` of an even polynomial `W(u^2)`. -/
def chExtractEven : ChPoly → ChPoly
  | [] => []
  | [c] => [c]
  | c :: _ :: cs => c :: chExtractEven cs

/-- Denominator-cleared Fermat polynomial
    `P_{r, s, n}(X) = s^n (X^n + (1 - X)^n) + r^n = s^n K_{r/s, n}(X) ∈ ℤ[X]` (`s >= 1`). -/
def chFermatKPoly (r : Int) (s n : Nat) : ChPoly :=
  chAdd
    (chScale (chIntPow (Int.ofNat s) n)
      (chAdd (chPowPoly [0, 1] n) (chPowPoly [1, -1] n)))
    [chIntPow r n]

/-- Centered even polynomial in `u = 2X - 1`:
    `E_{r, s, n}(u) = s^n ((1 + u)^n + (1 - u)^n) + (2r)^n = 2^n P_{r, s, n}((1 + u)/2)`. -/
def chEvenCenteredPoly (r : Int) (s n : Nat) : ChPoly :=
  chAdd
    (chScale (chIntPow (Int.ofNat s) n)
      (chAdd (chPowPoly [1, 1] n) (chPowPoly [1, -1] n)))
    [chIntPow (2 * r) n]

/-- Half-degree polynomial `W_{r, s, n}(w)` satisfying `W_{r, s, n}(u^2) = E_{r, s, n}(u)`. -/
def chHalfCenteredPoly (r : Int) (s n : Nat) : ChPoly :=
  chExtractEven (chEvenCenteredPoly r s n)

def ChIrreducibleQ (P : ChPoly) : Prop :=
  1 ≤ chDeg P ∧
  ∀ (m : Nat) (A B : ChPoly),
    1 ≤ m → 1 ≤ chDeg A → 1 ≤ chDeg B →
    ChPolyEq (chScale (Int.ofNat m) P) (chMul A B) → False

def ChHasRationalRoot (P : ChPoly) : Prop :=
  ∃ (u : Int) (v m : Nat) (Q : ChPoly),
    1 ≤ v ∧ 1 ≤ m ∧ ChPolyEq (chScale (Int.ofNat m) P) (chMul [-u, Int.ofNat v] Q)

def ChHasConjugateSplit (F : ChPoly) : Prop :=
  ∃ (m1 : Nat) (m2 : Int) (G : ChPoly),
    1 ≤ m1 ∧ m2 ≠ 0 ∧ 1 ≤ chDeg G ∧
    ChPolyEq (chScale (Int.ofNat m1) F) (chScale m2 (chMul G (chNegVar G)))

def ChIsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def ChIsCoprime (a b : Nat) : Prop :=
  ∀ d : Nat, d ∣ a → d ∣ b → d = 1

def ChIsEven (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k

def ChIsOdd (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k + 1

/-- Open half-degree Capelli irreducibility and non-conjugate-splitting hypothesis for `n >= 5`
    and `a = r / s ∈ ℚ \ {0, 1, -1}` (`n = 2, 3, 4` are proved unconditionally below). -/
def ChHigherCenteredCapelliSpec : Prop :=
  ∀ (r : Int) (s n : Nat),
    1 ≤ s → 5 ≤ n → r ≠ 0 → r ≠ Int.ofNat s → r + Int.ofNat s ≠ 0 →
    ChIrreducibleQ (chHalfCenteredPoly r s n) ∧
    ¬ ChHasConjugateSplit (chEvenCenteredPoly r s n)

/-- **Theorem 1 (Unconditional)**: Exact degree parity law (`deg K_{a,n} = n` for even `n >= 2`
    and `deg K_{a,n} + 1 = n` for odd `n >= 3`) and Karapetyan-Hambardzumyan Proposition 1.1
    bidirectional equivalence between rational roots of `K_{a,n}` (`n >= 2`, `a != 0, -1`) and
    nontrivial integer solutions of Fermat's equation `X^m + Y^m = Z^m` (`m >= 3`, `X Y Z != 0`). -/
theorem chal_thm1_degree_and_flt_equivalence :
    (∀ (r : Int) (s n : Nat), 1 ≤ s → 2 ≤ n →
      (ChIsEven n → chDeg (chFermatKPoly r s n) = n) ∧
      (ChIsOdd n → chDeg (chFermatKPoly r s n) + 1 = n)) ∧
    ((∃ (r : Int) (s n : Nat),
        1 ≤ s ∧ 2 ≤ n ∧ r ≠ 0 ∧ r + Int.ofNat s ≠ 0 ∧
        ChHasRationalRoot (chFermatKPoly r s n)) ↔
     (∃ (X Y Z : Int) (m : Nat),
        3 ≤ m ∧ X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
        chIntPow X m + chIntPow Y m = chIntPow Z m)) := by
  sorry

/-- **Theorem 2 (Unconditional)**: Universal `ℚ`-irreducibility of `K_{a, 2}` across all
    `a = r / s ∈ ℚ` (including `0, 1, -1`). -/
theorem chal_thm2_irreducible_deg_two (r : Int) {s : Nat} (hs : 1 ≤ s) :
    ChIrreducibleQ (chFermatKPoly r s 2) := by
  sorry

/-- **Theorem 3 (Unconditional)**: Universal `ℚ`-irreducibility of `K_{a, 3}` across all
    `a = r / s ∈ ℚ \ {0, -1}` (including `a = 1`) via zero-axiom Gauss cyclotomic descent. -/
theorem chal_thm3_irreducible_deg_three {r : Int} {s : Nat} (hs : 1 ≤ s)
    (hr0 : r ≠ 0) (hr_neg1 : r + Int.ofNat s ≠ 0) :
    ChIrreducibleQ (chFermatKPoly r s 3) := by
  sorry

/-- **Theorem 4 (Unconditional)**: Universal `ℚ`-irreducibility of `K_{a, 4}` across all
    `a = r / s ∈ ℚ \ {1, -1}` (including `a = 0`, isolating the unique reducible locus `a = ±1`)
    via dual quartic infinite descent. -/
theorem chal_thm4_irreducible_deg_four {r : Int} {s : Nat} (hs : 1 ≤ s)
    (hr_pos1 : r ≠ Int.ofNat s) (hr_neg1 : r + Int.ofNat s ≠ 0) :
    ChIrreducibleQ (chFermatKPoly r s 4) := by
  sorry

/-- **Theorem 5 (Unconditional)**: Universal even-exponent `ℚ`-irreducibility across all even
    `n >= 2` and all `a = r / s` with `v_2(a) <= -1` (`2 ∤ r`, `2 ∣ s`, removing the `v_2(a) = -1`
    restriction of Karapetyan-Hambardzumyan Theorem 1.3(c) for even exponents). -/
theorem chal_thm5_even_neg_two_adic {r : Int} {s n : Nat} (hs : 1 ≤ s)
    (hn : 2 ≤ n) (heven_n : ChIsEven n)
    (hodd_r : ¬ (Int.ofNat 2 ∣ r)) (heven_s : 2 ∣ s) :
    ChIrreducibleQ (chFermatKPoly r s n) := by
  sorry

/-- **Theorem 6 (Unconditional)**: Full Dumas single-segment Newton-polygon `ℚ`-irreducibility
    across all odd `n >= 3`, all primes `p ∤ n`, and all `a = r / s` with exact valuation
    `s = p^e * s0` (`e >= 1`, `p ∤ r`, `p ∤ s0`) satisfying `gcd(e, n - 1) = 1`. -/
theorem chal_thm6_odd_dumas_newton {r : Int} {s n p e s0 n1 : Nat}
    (hs : s = chNatPow p e * s0) (hs0 : 1 ≤ s0) (he : 1 ≤ e)
    (hn : 3 ≤ n) (hodd_n : ChIsOdd n) (hn1 : n1 + 1 = n)
    (hp : ChIsPrime p) (hp_n : ¬ (p ∣ n))
    (hp_r : ¬ (Int.ofNat p ∣ r)) (hp_s0 : ¬ (p ∣ s0))
    (hcop_en : ChIsCoprime e n1) :
    ChIrreducibleQ (chFermatKPoly r s n) := by
  sorry

/-- **Theorem 7 (Unconditional)**: Odd-prime exponent `ℚ`-irreducibility of `K_{a, p}` across all
    odd primes `p` and all `p`-integral rationals `a = r / s` with `p ∤ s` and `p ∤ (r + s)`
    (covering all integers `a ∈ ℤ` with `a ≢ -1 (mod p)`). -/
theorem chal_thm7_odd_prime_exponent {r : Int} {s p : Nat} (hs : 1 ≤ s)
    (hp : ChIsPrime p) (hodd_p : ChIsOdd p)
    (hp_s : ¬ (p ∣ s)) (hp_sum : ¬ (Int.ofNat p ∣ (r + Int.ofNat s))) :
    ChIrreducibleQ (chFermatKPoly r s p) := by
  sorry

/-- **Theorem 8 (Unconditional)**: Infinite exponent-parameter families `n = 2^k` (`k >= 1`,
    `v_2(a) >= 1`, covering all nonzero even integers) and `n = 3^u + 3^v` (`u, v >= 1`,
    `v_3(a) = 0`, via shifted mod-9 congruence `(2^n + 1) s^n + r^n ≡ 3 (mod 9)`). -/
theorem chal_thm8_dyadic_and_ternary_bipower :
    (∀ (r : Int) (s k : Nat),
      1 ≤ s → 1 ≤ k → (Int.ofNat 2 ∣ r) → ¬ (2 ∣ s) →
      ChIrreducibleQ (chFermatKPoly r s (chNatPow 2 k))) ∧
    (∀ (r : Int) (s u v : Nat),
      1 ≤ s → 1 ≤ u → 1 ≤ v → ¬ (Int.ofNat 3 ∣ r) → ¬ (3 ∣ s) →
      ChIrreducibleQ (chFermatKPoly r s (chNatPow 3 u + chNatPow 3 v))) := by
  sorry

/-- **Theorem 9 (Unconditional Capelli Equivalence + Conditional Global Resolution)**:
    Unconditionally across all `n >= 2` and `s >= 1`, `K_{r/s, n}` is `ℚ`-irreducible if and only
    if its half-degree polynomial `W_{r, s, n}` is `ℚ`-irreducible and `E_{r, s, n}(u)` admits no
    conjugate splitting; consequently, under `ChHigherCenteredCapelliSpec` (`n >= 5`, combined
    with unconditional Theorems 2-4 for `n = 2, 3, 4`), Question 1.2 holds globally for all
    `n >= 2` and all `a = r / s ∈ ℚ \ {0, 1, -1}`. -/
theorem chal_thm9_global_capelli_and_conditional :
    (∀ (r : Int) (s n : Nat), 1 ≤ s → 2 ≤ n →
      (ChIrreducibleQ (chFermatKPoly r s n) ↔
       (ChIrreducibleQ (chHalfCenteredPoly r s n) ∧
        ¬ ChHasConjugateSplit (chEvenCenteredPoly r s n)))) ∧
    (ChHigherCenteredCapelliSpec →
      ∀ (r : Int) (s n : Nat),
        1 ≤ s → 2 ≤ n → r ≠ 0 → r ≠ Int.ofNat s → r + Int.ofNat s ≠ 0 →
        ChIrreducibleQ (chFermatKPoly r s n)) := by
  sorry

end FermatPolynomialsChallenge
