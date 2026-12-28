module

public import FermatPoly

@[expose] public section

/-!
# Solution Module (`Solution.lean`)

Supplies pure-kernel (`propext`, `Quot.sound`, `Classical.choice` only; zero `sorry`,
zero `Lean.ofReduceBool`) proofs of all 9 declarations in `Challenge.lean`.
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

/-! ### Internal Equivalence Bridges (`Challenge` ↔ `FermatPoly`) -/

private theorem chCoeff_eq : ∀ (P : ChPoly) (k : Nat),
    chCoeff P k = FermatPoly.polyCoeff P k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, k + 1 => chCoeff_eq cs k

private theorem chPolyEq_iff {P Q : ChPoly} :
    ChPolyEq P Q ↔ FermatPoly.PolyEq P Q := by
  unfold ChPolyEq FermatPoly.PolyEq
  simp only [chCoeff_eq]

private theorem chTrim_eq : ∀ P : ChPoly, chTrim P = FermatPoly.polyTrim P
  | [] => rfl
  | c :: cs => by
    unfold chTrim FermatPoly.polyTrim
    rw [chTrim_eq cs]
    cases FermatPoly.polyTrim cs <;> rfl

private theorem chDegAux_eq : ∀ L : ChPoly, chDegAux L = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
    simp only [chDegAux, chDegAux_eq (y :: ys), List.length_cons]
    omega

private theorem chDeg_eq (P : ChPoly) : chDeg P = FermatPoly.polyDeg P := by
  unfold chDeg FermatPoly.polyDeg
  rw [chTrim_eq, chDegAux_eq]

private theorem chAdd_eq : ∀ (P Q : ChPoly), chAdd P Q = FermatPoly.polyAdd P Q
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, q :: qs => congrArg ((p + q) :: ·) (chAdd_eq ps qs)

private theorem chScale_eq (a : Int) : ∀ P : ChPoly, chScale a P = FermatPoly.polyScale a P
  | [] => rfl
  | p :: ps => congrArg ((a * p) :: ·) (chScale_eq a ps)

private theorem chMul_eq : ∀ (P Q : ChPoly), chMul P Q = FermatPoly.polyMul P Q
  | [], _ => rfl
  | p :: ps, qs => by
    unfold chMul FermatPoly.polyMul
    rw [chAdd_eq, chScale_eq, chMul_eq ps qs]

private theorem chPowPoly_eq (P : ChPoly) : ∀ n : Nat,
    chPowPoly P n = FermatPoly.polyPow P n
  | 0 => rfl
  | n + 1 => by
    unfold chPowPoly FermatPoly.polyPow
    rw [chMul_eq, chPowPoly_eq P n]

private theorem chNatPow_eq (b : Nat) : ∀ n : Nat, chNatPow b n = FermatPoly.natPow b n
  | 0 => rfl
  | n + 1 => congrArg (b * ·) (chNatPow_eq b n)

private theorem chIntPow_eq (z : Int) : ∀ n : Nat, chIntPow z n = FermatPoly.intPow z n
  | 0 => rfl
  | n + 1 => congrArg (z * ·) (chIntPow_eq z n)

private theorem chNegVarAux_eq : ∀ (b : Bool) (P : ChPoly),
    chNegVarAux b P = FermatPoly.polyNegVarAux b P
  | _, [] => rfl
  | false, c :: cs => congrArg (c :: ·) (chNegVarAux_eq true cs)
  | true, c :: cs => congrArg ((-c) :: ·) (chNegVarAux_eq false cs)

private theorem chNegVar_eq (P : ChPoly) : chNegVar P = FermatPoly.polyNegVar P :=
  chNegVarAux_eq false P

private theorem chExtractEven_eq : ∀ P : ChPoly,
    chExtractEven P = FermatPoly.polyExtractEven P
  | [] => rfl
  | [_] => rfl
  | c :: _ :: cs => congrArg (c :: ·) (chExtractEven_eq cs)

private theorem chFermatKPoly_eq (r : Int) (s n : Nat) :
    chFermatKPoly r s n = FermatPoly.fermatKPoly r s n := by
  unfold chFermatKPoly FermatPoly.fermatKPoly
  simp only [chAdd_eq, chScale_eq, chIntPow_eq, chPowPoly_eq]

private theorem chEvenCenteredPoly_eq (r : Int) (s n : Nat) :
    chEvenCenteredPoly r s n = FermatPoly.evenCenteredPoly r s n := by
  unfold chEvenCenteredPoly FermatPoly.evenCenteredPoly
  simp only [chAdd_eq, chScale_eq, chIntPow_eq, chPowPoly_eq]

private theorem chHalfCenteredPoly_eq (r : Int) (s n : Nat) :
    chHalfCenteredPoly r s n = FermatPoly.halfCenteredPoly r s n := by
  unfold chHalfCenteredPoly FermatPoly.halfCenteredPoly
  rw [chExtractEven_eq, chEvenCenteredPoly_eq]

private theorem chIrreducibleQ_iff (P : ChPoly) :
    ChIrreducibleQ P ↔ FermatPoly.IsIrreducibleQPoly P := by
  unfold ChIrreducibleQ FermatPoly.IsIrreducibleQPoly
  simp only [chDeg_eq, chScale_eq, chMul_eq, chPolyEq_iff]

private theorem chHasRationalRoot_iff (P : ChPoly) :
    ChHasRationalRoot P ↔ FermatPoly.HasRationalRoot P := by
  unfold ChHasRationalRoot FermatPoly.HasRationalRoot
  simp only [chScale_eq, chMul_eq, chPolyEq_iff]

private theorem chHasConjugateSplit_iff (F : ChPoly) :
    ChHasConjugateSplit F ↔ FermatPoly.HasConjugateSplit F := by
  unfold ChHasConjugateSplit FermatPoly.HasConjugateSplit
  simp only [chDeg_eq, chScale_eq, chMul_eq, chNegVar_eq, chPolyEq_iff]

private theorem chHigherSpec_iff :
    ChHigherCenteredCapelliSpec ↔ FermatPoly.HigherCenteredCapelliSpec := by
  unfold ChHigherCenteredCapelliSpec FermatPoly.HigherCenteredCapelliSpec
  simp only [chHalfCenteredPoly_eq, chEvenCenteredPoly_eq,
             chIrreducibleQ_iff, chHasConjugateSplit_iff]

/-! ### Proofs of All 9 Challenge Theorems -/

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
  unfold ChIsEven ChIsOdd
  simp only [chDeg_eq, chFermatKPoly_eq, chHasRationalRoot_iff, chIntPow_eq]
  exact FermatPoly.thm1_degree_and_flt_equivalence

theorem chal_thm2_irreducible_deg_two (r : Int) {s : Nat} (hs : 1 ≤ s) :
    ChIrreducibleQ (chFermatKPoly r s 2) := by
  rw [chFermatKPoly_eq, chIrreducibleQ_iff]
  exact FermatPoly.thm2_irreducible_deg_two r hs

theorem chal_thm3_irreducible_deg_three {r : Int} {s : Nat} (hs : 1 ≤ s)
    (hr0 : r ≠ 0) (hr_neg1 : r + Int.ofNat s ≠ 0) :
    ChIrreducibleQ (chFermatKPoly r s 3) := by
  rw [chFermatKPoly_eq, chIrreducibleQ_iff]
  exact FermatPoly.thm3_irreducible_deg_three hs hr0 hr_neg1

theorem chal_thm4_irreducible_deg_four {r : Int} {s : Nat} (hs : 1 ≤ s)
    (hr_pos1 : r ≠ Int.ofNat s) (hr_neg1 : r + Int.ofNat s ≠ 0) :
    ChIrreducibleQ (chFermatKPoly r s 4) := by
  rw [chFermatKPoly_eq, chIrreducibleQ_iff]
  exact FermatPoly.thm4_irreducible_deg_four hs hr_pos1 hr_neg1

theorem chal_thm5_even_neg_two_adic {r : Int} {s n : Nat} (hs : 1 ≤ s)
    (hn : 2 ≤ n) (heven_n : ChIsEven n)
    (hodd_r : ¬ (Int.ofNat 2 ∣ r)) (heven_s : 2 ∣ s) :
    ChIrreducibleQ (chFermatKPoly r s n) := by
  rw [chFermatKPoly_eq, chIrreducibleQ_iff]
  exact FermatPoly.thm5_even_neg_two_adic hs hn heven_n hodd_r heven_s

theorem chal_thm6_odd_dumas_newton {r : Int} {s n p e s0 n1 : Nat}
    (hs : s = chNatPow p e * s0) (hs0 : 1 ≤ s0) (he : 1 ≤ e)
    (hn : 3 ≤ n) (hodd_n : ChIsOdd n) (hn1 : n1 + 1 = n)
    (hp : ChIsPrime p) (hp_n : ¬ (p ∣ n))
    (hp_r : ¬ (Int.ofNat p ∣ r)) (hp_s0 : ¬ (p ∣ s0))
    (hcop_en : ChIsCoprime e n1) :
    ChIrreducibleQ (chFermatKPoly r s n) := by
  rw [chNatPow_eq] at hs
  rw [chFermatKPoly_eq, chIrreducibleQ_iff]
  exact FermatPoly.thm6_odd_dumas_newton hs hs0 he hn hodd_n hn1 hp hp_n hp_r hp_s0 hcop_en

theorem chal_thm7_odd_prime_exponent {r : Int} {s p : Nat} (hs : 1 ≤ s)
    (hp : ChIsPrime p) (hodd_p : ChIsOdd p)
    (hp_s : ¬ (p ∣ s)) (hp_sum : ¬ (Int.ofNat p ∣ (r + Int.ofNat s))) :
    ChIrreducibleQ (chFermatKPoly r s p) := by
  rw [chFermatKPoly_eq, chIrreducibleQ_iff]
  exact FermatPoly.thm7_odd_prime_exponent hs hp hodd_p hp_s hp_sum

theorem chal_thm8_dyadic_and_ternary_bipower :
    (∀ (r : Int) (s k : Nat),
      1 ≤ s → 1 ≤ k → (Int.ofNat 2 ∣ r) → ¬ (2 ∣ s) →
      ChIrreducibleQ (chFermatKPoly r s (chNatPow 2 k))) ∧
    (∀ (r : Int) (s u v : Nat),
      1 ≤ s → 1 ≤ u → 1 ≤ v → ¬ (Int.ofNat 3 ∣ r) → ¬ (3 ∣ s) →
      ChIrreducibleQ (chFermatKPoly r s (chNatPow 3 u + chNatPow 3 v))) := by
  simp only [chNatPow_eq, chFermatKPoly_eq, chIrreducibleQ_iff]
  exact FermatPoly.thm8_dyadic_and_ternary_bipower

theorem chal_thm9_global_capelli_and_conditional :
    (∀ (r : Int) (s n : Nat), 1 ≤ s → 2 ≤ n →
      (ChIrreducibleQ (chFermatKPoly r s n) ↔
       (ChIrreducibleQ (chHalfCenteredPoly r s n) ∧
        ¬ ChHasConjugateSplit (chEvenCenteredPoly r s n)))) ∧
    (ChHigherCenteredCapelliSpec →
      ∀ (r : Int) (s n : Nat),
        1 ≤ s → 2 ≤ n → r ≠ 0 → r ≠ Int.ofNat s → r + Int.ofNat s ≠ 0 →
        ChIrreducibleQ (chFermatKPoly r s n)) := by
  simp only [chFermatKPoly_eq, chHalfCenteredPoly_eq, chEvenCenteredPoly_eq,
             chIrreducibleQ_iff, chHasConjugateSplit_iff, chHigherSpec_iff]
  exact FermatPoly.thm9_global_capelli_and_conditional

end FermatPolynomialsChallenge
