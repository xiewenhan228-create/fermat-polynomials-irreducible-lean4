module

public import FermatPoly.QuarticDescent

@[expose] public section

/-!
# Degree Parity, FLT Rational-Root Equivalence, Infinite Families & Capelli Synthesis
(`FermatPoly/InfiniteFamilies.lean`)

Establishes in pure core Lean 4 (`Init` only, zero custom axioms, zero `sorry`):
1. Exact binomial coefficients `natBinom`, absorption identity, prime divisibility of `binom(p, k)`,
   Fermat's Little Theorem over `ℤ`, and iterated polynomial Frobenius congruences mod `p`;
2. **Theorem 1 (Unconditional)**: Exact degree parity law for `K_{a, n}` (`deg = n` for even `n ≥ 2`,
   `deg + 1 = n` for odd `n ≥ 3`) and bidirectional rational-root equivalence with Fermat's Last Theorem;
3. **Theorem 5 (Unconditional)**: Universal even-exponent `ℚ`-irreducibility across all `v_2(a) ≤ -1`;
4. **Theorem 6 (Unconditional)**: Full Dumas single-segment Newton-polygon `ℚ`-irreducibility for odd `n`;
5. **Theorem 7 (Unconditional)**: Odd-prime exponent `ℚ`-irreducibility across `p ∤ s, p ∤ (r + s)`;
6. **Theorem 8 (Unconditional)**: Dyadic `n = 2^k` (`v_2(a) ≥ 1`) and ternary bi-power `n = 3^u + 3^v`
   (`u, v ≥ 1`, `v_3(a) = 0`) infinite families;
7. **Theorem 9 (Unconditional Capelli Equivalence + Conditional Global Resolution)**.
-/

namespace FermatPoly

/-! ### Binomial Coefficients & Linear Power Expansion -/

def natBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natBinom n k + natBinom n (k + 1)

@[simp] theorem natBinom_zero_right (n : Nat) : natBinom n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem natBinom_zero_succ (k : Nat) : natBinom 0 (k + 1) = 0 := rfl

theorem natBinom_succ_succ (n k : Nat) :
    natBinom (n + 1) (k + 1) = natBinom n k + natBinom n (k + 1) := rfl

theorem natBinom_gt : ∀ (n k : Nat), n < k → natBinom n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [natBinom_succ_succ, natBinom_gt n k (by omega), natBinom_gt n (k + 1) (by omega)]

theorem natBinom_self : ∀ n : Nat, natBinom n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [natBinom_succ_succ, natBinom_self n, natBinom_gt n (n + 1) (by omega)]

theorem natBinom_one_right : ∀ n : Nat, natBinom n 1 = n
  | 0 => rfl
  | n + 1 => by
    rw [natBinom_succ_succ, natBinom_zero_right, natBinom_one_right n]
    omega

theorem natBinom_pred : ∀ m : Nat, natBinom (m + 1) m = m + 1
  | 0 => rfl
  | m + 1 => by
    rw [natBinom_succ_succ, natBinom_pred m, natBinom_self (m + 1)]

theorem natBinom_absorb : ∀ (m k : Nat),
    (k + 1) * natBinom (m + 1) (k + 1) = (m + 1) * natBinom m k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [natBinom]
  | m + 1, 0 => by
    simp only [Nat.zero_add, Nat.one_mul, natBinom_zero_right, Nat.mul_one, natBinom_one_right]
  | m + 1, k + 1 => by
    rw [natBinom_succ_succ (m + 1) (k + 1)]
    have ih1 := natBinom_absorb m k
    have ih2 := natBinom_absorb m (k + 1)
    have hstep : (k + 2) * (natBinom (m + 1) (k + 1) + natBinom (m + 1) (k + 2)) =
        ((k + 1) * natBinom (m + 1) (k + 1) + (k + 2) * natBinom (m + 1) (k + 2)) +
        natBinom (m + 1) (k + 1) := by grind
    rw [hstep, ih1, ih2]
    have hrec : natBinom (m + 1) (k + 1) = natBinom m k + natBinom m (k + 1) := rfl
    grind

theorem prime_dvd_natBinom {p k : Nat} (hp : IsNatPrime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ natBinom p k := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have habs := natBinom_absorb m j
  rw [← hm, ← hj] at habs
  have hdvd : p ∣ k * natBinom p k := ⟨natBinom m j, habs⟩
  rcases prime_dvd_mul hp hdvd with hpk | hpb
  · exfalso
    have hle := Nat.le_of_dvd (by omega) hpk
    omega
  · exact hpb

theorem polyCoeff_mul_linear_zero (a b : Int) (Q : IntPoly) :
    polyCoeff (polyMul [a, b] Q) 0 = a * polyCoeff Q 0 := by
  rw [polyMul_cons, polyCoeff_add, polyCoeff_scale]
  simp

theorem polyCoeff_mul_linear_succ (a b : Int) (Q : IntPoly) (k : Nat) :
    polyCoeff (polyMul [a, b] Q) (k + 1) = a * polyCoeff Q (k + 1) + b * polyCoeff Q k := by
  rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, polyCoeff_cons_succ,
      polyMul_cons, polyCoeff_add, polyCoeff_scale]
  have hz : polyCoeff (0 :: polyMul [] Q) k = 0 := by cases k <;> rfl
  rw [hz, Int.add_zero]

theorem polyCoeff_pow_linear (a b : Int) : ∀ (n k : Nat),
    polyCoeff (polyPow [a, b] n) k =
      Int.ofNat (natBinom n k) * intPow a (n - k) * intPow b k
  | 0, 0 => by simp [polyPow, natBinom, intPow]
  | 0, k + 1 => by simp [polyPow, natBinom]
  | n + 1, 0 => by
    unfold polyPow
    rw [polyCoeff_mul_linear_zero, polyCoeff_pow_linear a b n 0]
    simp only [natBinom_zero_right, Nat.sub_zero, intPow_zero, intPow_succ]
    change a * ((1 : Int) * intPow a n * 1) = (1 : Int) * (a * intPow a n) * 1
    grind
  | n + 1, k + 1 => by
    unfold polyPow
    rw [polyCoeff_mul_linear_succ, polyCoeff_pow_linear a b n (k + 1),
        polyCoeff_pow_linear a b n k]
    by_cases hgt : n < k
    · rw [natBinom_gt n (k + 1) (by omega), natBinom_gt n k hgt,
          natBinom_gt (n + 1) (k + 1) (by omega)]
      change a * ((0 : Int) * intPow a (n - (k + 1)) * intPow b (k + 1)) +
             b * ((0 : Int) * intPow a (n - k) * intPow b k) =
             (0 : Int) * intPow a (n + 1 - (k + 1)) * intPow b (k + 1)
      grind
    · by_cases heq : k = n
      · subst heq
        have hk_sub : k - (k + 1) = 0 := by omega
        rw [natBinom_gt k (k + 1) (by omega), natBinom_self k, natBinom_self (k + 1), hk_sub]
        simp only [Nat.sub_self, intPow_zero, intPow_succ, Int.ofNat_eq_natCast]
        grind
      · have hlt : k < n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1, natBinom_succ_succ, hsub2, intPow_succ a (n - (k + 1)), intPow_succ b k]
        simp only [Int.ofNat_eq_natCast]
        push_cast
        grind

/-! ### Scaling Bridge `scaledLPoly(s X) = fermatKPoly(X)` & Coefficient Formulas -/

theorem polyPow_scale (c : Int) (P : IntPoly) : ∀ m : Nat,
    PolyEq (polyPow (polyScale c P) m) (polyScale (intPow c m) (polyPow P m))
  | 0 => fun k => by simp [polyPow, intPow, polyScale]
  | m + 1 => by
    unfold polyPow intPow
    apply PolyEq.trans (PolyEq.mul_right (polyScale c P) (polyPow_scale c P m))
    apply PolyEq.trans (polyScale_mul c P _)
    apply PolyEq.trans (PolyEq.scale_congr c (polyMul_scale P (intPow c m) (polyPow P m)))
    intro k
    rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale]
    grind

theorem polyPow_congr {A B : IntPoly} (hab : PolyEq A B) : ∀ m : Nat,
    PolyEq (polyPow A m) (polyPow B m)
  | 0 => PolyEq.refl _
  | m + 1 => by
    unfold polyPow
    exact PolyEq.trans (PolyEq.mul_left _ hab) (PolyEq.mul_right B (polyPow_congr hab m))

theorem scaledL_comp_eq_fermatK (r : Int) (s n : Nat) :
    PolyEq (polyComp (scaledLPoly r s n) [0, Int.ofNat s]) (fermatKPoly r s n) := by
  let S := Int.ofNat s
  unfold scaledLPoly fermatKPoly
  apply PolyEq.trans (polyComp_add _ [intPow r n] [0, S])
  have hconst : PolyEq (polyComp [intPow r n] [0, S]) [intPow r n] := by
    intro k
    change polyCoeff (polyAdd [intPow r n] (polyMul [0, S] [])) k = polyCoeff [intPow r n] k
    rw [polyCoeff_add, polyMul_nil_right [0, S] k, polyCoeff_nil, Int.add_zero]
  have hl1 : PolyEq (polyComp [0, 1] [0, S]) (polyScale S [0, 1]) := by
    intro k
    cases k with
    | zero => simp [polyComp, polyAdd, polyMul, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyComp, polyAdd, polyMul, polyScale]
      | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
  have hl2 : PolyEq (polyComp [S, -1] [0, S]) (polyScale S [1, -1]) := by
    intro k
    cases k with
    | zero => simp [polyComp, polyAdd, polyMul, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyComp, polyAdd, polyMul, polyScale]
      | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
  have hp1 : PolyEq (polyComp (polyPow [0, 1] n) [0, S])
      (polyScale (intPow S n) (polyPow [0, 1] n)) :=
    PolyEq.trans (polyComp_pow [0, 1] n [0, S])
      (PolyEq.trans (polyPow_congr hl1 n) (polyPow_scale S [0, 1] n))
  have hp2 : PolyEq (polyComp (polyPow [S, -1] n) [0, S])
      (polyScale (intPow S n) (polyPow [1, -1] n)) :=
    PolyEq.trans (polyComp_pow [S, -1] n [0, S])
      (PolyEq.trans (polyPow_congr hl2 n) (polyPow_scale S [1, -1] n))
  have hsum : PolyEq (polyComp (polyAdd (polyPow [0, 1] n) (polyPow [S, -1] n)) [0, S])
      (polyScale (intPow S n) (polyAdd (polyPow [0, 1] n) (polyPow [1, -1] n))) := by
    apply PolyEq.trans (polyComp_add _ _ [0, S])
    apply PolyEq.trans (PolyEq.add_congr hp1 hp2)
    intro k
    simp only [polyCoeff_add, polyCoeff_scale]
    grind
  exact PolyEq.add_congr hsum hconst

theorem fermatK_deg_eq_scaledL (r : Int) {s : Nat} (hs : 1 ≤ s) (n : Nat) :
    polyDeg (fermatKPoly r s n) = polyDeg (scaledLPoly r s n) := by
  rw [← polyDeg_eq_of_PolyEq (scaledL_comp_eq_fermatK r s n),
      polyDeg_eq_of_PolyEq (polyComp_monom_linear_eq_scalePow (Int.ofNat s) (scaledLPoly r s n)),
      polyDeg_scalePow (int_ofNat_ne_zero hs)]

theorem fermatK_irreducible_iff_scaledL (r : Int) {s : Nat} (hs : 1 ≤ s) (n : Nat) :
    IsIrreducibleQPoly (fermatKPoly r s n) ↔ IsIrreducibleQPoly (scaledLPoly r s n) := by
  rw [← irreducible_polyEq_iff (scaledL_comp_eq_fermatK r s n),
      irreducible_comp_linear_iff (int_ofNat_ne_zero hs) 0]

theorem scaledL_coeff_zero (r : Int) (s : Nat) {n : Nat} (hn : 1 ≤ n) :
    polyCoeff (scaledLPoly r s n) 0 = intPow (Int.ofNat s) n + intPow r n := by
  unfold scaledLPoly
  rw [polyCoeff_add, polyCoeff_add, polyCoeff_pow_X, polyCoeff_pow_linear]
  have hne : (0 : Nat) ≠ n := by omega
  simp only [hne, ↓reduceIte, natBinom_zero_right, Nat.sub_zero, intPow_zero, polyCoeff_singleton]
  change 0 + (1 : Int) * intPow (Int.ofNat s) n * 1 + intPow r n =
         intPow (Int.ofNat s) n + intPow r n
  omega

theorem scaledL_coeff_mid (r : Int) (s : Nat) {n k : Nat} (hk1 : 1 ≤ k) (hk2 : k < n) :
    polyCoeff (scaledLPoly r s n) k =
      Int.ofNat (natBinom n k) * intPow (Int.ofNat s) (n - k) * intPow (-1) k := by
  unfold scaledLPoly
  rw [polyCoeff_add, polyCoeff_add, polyCoeff_pow_X, polyCoeff_pow_linear, polyCoeff_singleton]
  have hne1 : k ≠ n := by omega
  have hne0 : k ≠ 0 := by omega
  simp only [hne1, hne0, ↓reduceIte, Int.zero_add, Int.add_zero]

theorem scaledL_coeff_top (r : Int) (s : Nat) {n : Nat} (hn : 1 ≤ n) :
    polyCoeff (scaledLPoly r s n) n = 1 + intPow (-1) n := by
  unfold scaledLPoly
  rw [polyCoeff_add, polyCoeff_add, polyCoeff_pow_X, polyCoeff_pow_linear, polyCoeff_singleton]
  have hne0 : n ≠ 0 := by omega
  simp only [ ↓reduceIte, hne0, natBinom_self, Nat.sub_self, intPow_zero, Int.add_zero]
  change 1 + (1 : Int) * 1 * intPow (-1) n = 1 + intPow (-1) n
  omega

theorem scaledL_coeff_gt (r : Int) (s : Nat) {n k : Nat} (hk : n < k) :
    polyCoeff (scaledLPoly r s n) k = 0 := by
  unfold scaledLPoly
  rw [polyCoeff_add, polyCoeff_add, polyCoeff_pow_X, polyCoeff_pow_linear, polyCoeff_singleton]
  have hne1 : k ≠ n := by omega
  have hne0 : k ≠ 0 := by omega
  rw [natBinom_gt n k hk]
  simp only [hne1, hne0, ↓reduceIte]
  change 0 + (0 : Int) * intPow (Int.ofNat s) (n - k) * intPow (-1) k + 0 = 0
  grind

theorem scaledL_deg_even (r : Int) (s : Nat) {n : Nat} (hn : 2 ≤ n)
    (heven : ∃ m : Nat, n = 2 * m) :
    polyDeg (scaledLPoly r s n) = n := by
  obtain ⟨m, hm⟩ := heven
  have htop : polyCoeff (scaledLPoly r s n) n = 2 := by
    rw [scaledL_coeff_top r s (by omega), hm, intPow_neg_one_even m]
    rfl
  exact (polyDeg_eq_of_lead (by rw [htop]; decide)
    (fun k hk => scaledL_coeff_gt r s hk)).1

theorem scaledL_coeff_pred_odd (r : Int) (s : Nat) {n : Nat} (hn : 3 ≤ n)
    (hodd : ∃ m : Nat, n = 2 * m + 1) :
    polyCoeff (scaledLPoly r s n) (n - 1) = Int.ofNat n * Int.ofNat s := by
  obtain ⟨m, hm⟩ := hodd
  have hpred : n - 1 = 2 * m := by omega
  rw [scaledL_coeff_mid r s (by omega : 1 ≤ n - 1) (by omega : n - 1 < n)]
  have hbin : natBinom n (n - 1) = n := by
    have h1 : n = (2 * m) + 1 := hm
    rw [hpred, h1, natBinom_pred (2 * m)]
  have hsub : n - (n - 1) = 1 := by omega
  rw [hbin, hsub, hpred, intPow_neg_one_even m]
  simp only [intPow]
  grind

theorem scaledL_deg_odd (r : Int) {s : Nat} (hs : 1 ≤ s) {n : Nat} (hn : 2 ≤ n)
    (hodd : ∃ m : Nat, n = 2 * m + 1) :
    polyDeg (scaledLPoly r s n) + 1 = n := by
  have hn3 : 3 ≤ n := by obtain ⟨m, hm⟩ := hodd; omega
  have hpred_ne : polyCoeff (scaledLPoly r s n) (n - 1) ≠ 0 := by
    rw [scaledL_coeff_pred_odd r s hn3 hodd]
    exact Int.mul_ne_zero (int_ofNat_ne_zero (by omega)) (int_ofNat_ne_zero hs)
  have htop_zero : polyCoeff (scaledLPoly r s n) n = 0 := by
    obtain ⟨m, hm⟩ := hodd
    rw [scaledL_coeff_top r s (by omega), hm, intPow_neg_one_odd m]
    omega
  have hgt : ∀ k : Nat, n - 1 < k → polyCoeff (scaledLPoly r s n) k = 0 := by
    intro k hk
    by_cases heq : k = n
    · subst heq; exact htop_zero
    · exact scaledL_coeff_gt r s (by omega)
  have hd := (polyDeg_eq_of_lead hpred_ne hgt).1
  omega

/-! ### Homogeneous Evaluation, Factor Theorem, and Proof of Theorem 1 -/

def homSum (u V : Int) (N : Nat) (P : IntPoly) : Int :=
  finSumInt (N + 1) (fun k => polyCoeff P k * intPow u k * intPow V (N - k))

theorem homSum_congr {P Q : IntPoly} (h : PolyEq P Q) (u V : Int) (N : Nat) :
    homSum u V N P = homSum u V N Q := by
  unfold homSum
  apply finSumInt_congr
  intro k _; rw [h k]

theorem homSum_add (u V : Int) (N : Nat) (A B : IntPoly) :
    homSum u V N (polyAdd A B) = homSum u V N A + homSum u V N B := by
  unfold homSum
  rw [← finSumInt_add]
  apply finSumInt_congr
  intro k _; rw [polyCoeff_add]; grind

theorem homSum_scale (u V : Int) (N : Nat) (c : Int) (A : IntPoly) :
    homSum u V N (polyScale c A) = c * homSum u V N A := by
  unfold homSum
  rw [← finSumInt_mul_left]
  apply finSumInt_congr
  intro k _; rw [polyCoeff_scale]; grind

theorem homSum_shift_deg (u V : Int) {P : IntPoly} {M : Nat}
    (hgt : ∀ k : Nat, M < k → polyCoeff P k = 0) :
    ∀ D : Nat, homSum u V (M + D) P = intPow V D * homSum u V M P
  | 0 => by simp [homSum]
  | D + 1 => by
    have h1 : M + (D + 1) + 1 = (M + D + 1) + 1 := by omega
    unfold homSum
    rw [h1, finSumInt_succ, hgt (M + D + 1) (by omega), Int.zero_mul, Int.zero_mul, Int.add_zero]
    have ih := homSum_shift_deg u V hgt D
    unfold homSum at ih
    have hpull : finSumInt (M + D + 1)
        (fun k => polyCoeff P k * intPow u k * intPow V (M + (D + 1) - k)) =
        V * finSumInt (M + D + 1)
        (fun k => polyCoeff P k * intPow u k * intPow V (M + D - k)) := by
      rw [← finSumInt_mul_left]
      apply finSumInt_congr
      intro k hk
      have hsub : M + (D + 1) - k = (M + D - k) + 1 := by omega
      rw [hsub, intPow_succ]
      grind
    rw [hpull, ih, intPow_succ]
    grind

theorem homSum_mul_linear_telescoping (u V : Int) (Q : IntPoly) :
    ∀ M : Nat,
      homSum u V M (polyMul [-u, V] Q) = - polyCoeff Q M * intPow u (M + 1)
  | 0 => by
    unfold homSum
    simp only [finSumInt, polyCoeff_mul_linear_zero, Nat.sub_zero, intPow_zero, intPow_succ]
    grind
  | M + 1 => by
    unfold homSum
    rw [finSumInt_succ]
    have hfirst : finSumInt (M + 1)
        (fun k => polyCoeff (polyMul [-u, V] Q) k * intPow u k * intPow V (M + 1 - k)) =
        V * homSum u V M (polyMul [-u, V] Q) := by
      unfold homSum
      rw [← finSumInt_mul_left]
      apply finSumInt_congr
      intro k hk
      have hsub : M + 1 - k = (M - k) + 1 := by omega
      rw [hsub, intPow_succ]
      grind
    rw [hfirst, homSum_mul_linear_telescoping u V Q M, polyCoeff_mul_linear_succ]
    simp only [Nat.sub_self, intPow_zero, intPow_succ]
    grind

theorem homSum_mul_linear_step (a b u V : Int) {A : IntPoly} {m : Nat}
    (hgt : ∀ k : Nat, m < k → polyCoeff A k = 0) :
    homSum u V (m + 1) (polyMul [a, b] A) = (a * V + b * u) * homSum u V m A := by
  unfold homSum
  rw [finSumInt_succ_first (m + 1)]
  simp only [polyCoeff_mul_linear_zero, intPow_zero, Nat.sub_zero, polyCoeff_mul_linear_succ]
  -- Split the remaining sum of (m + 1) terms into a * (...) + b * (...)
  have hsplit : finSumInt (m + 1) (fun i =>
      (a * polyCoeff A (i + 1) + b * polyCoeff A i) * intPow u (i + 1) * intPow V (m + 1 - (i + 1))) =
      finSumInt (m + 1) (fun i =>
        a * (polyCoeff A (i + 1) * intPow u (i + 1) * intPow V (m + 1 - (i + 1)))) +
      finSumInt (m + 1) (fun i =>
        b * u * (polyCoeff A i * intPow u i * intPow V (m - i))) := by
    rw [← finSumInt_add]
    apply finSumInt_congr
    intro i _
    have hsub : m + 1 - (i + 1) = m - i := by omega
    rw [hsub, intPow_succ u i]
    grind
  rw [hsplit, finSumInt_mul_left, finSumInt_mul_left]
  -- Notice the first sum has last term i = m equal to 0 because polyCoeff A (m + 1) = 0!
  rw [finSumInt_succ m (fun i => polyCoeff A (i + 1) * intPow u (i + 1) * intPow V (m + 1 - (i + 1))),
      hgt (m + 1) (by omega), Int.zero_mul, Int.zero_mul, Int.add_zero]
  -- And a * polyCoeff A 0 * 1 * intPow V (m + 1) + a * sum_{i=0}^{m-1} ... = a * V * homSum u V m A!
  have ha_part : a * polyCoeff A 0 * 1 * intPow V (m + 1) +
      a * finSumInt m (fun i => polyCoeff A (i + 1) * intPow u (i + 1) * intPow V (m + 1 - (i + 1))) =
      a * V * finSumInt (m + 1) (fun k => polyCoeff A k * intPow u k * intPow V (m - k)) := by
    rw [finSumInt_succ_first m (fun k => polyCoeff A k * intPow u k * intPow V (m - k))]
    simp only [intPow_zero, Nat.sub_zero]
    have hinner : finSumInt m (fun i => polyCoeff A (i + 1) * intPow u (i + 1) * intPow V (m + 1 - (i + 1))) =
        V * finSumInt m (fun i => polyCoeff A (i + 1) * intPow u (i + 1) * intPow V (m - (i + 1))) := by
      rw [← finSumInt_mul_left]
      apply finSumInt_congr
      intro i hi
      have hsub : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by omega
      rw [hsub, intPow_succ V (m - (i + 1))]
      grind
    rw [hinner, intPow_succ V m]
    grind
  grind

theorem homSum_pow_linear (a b u V : Int) : ∀ n : Nat,
    homSum u V n (polyPow [a, b] n) = intPow (a * V + b * u) n
  | 0 => by simp [homSum, finSumInt, polyPow, intPow]
  | n + 1 => by
    unfold polyPow
    rw [homSum_mul_linear_step a b u V (fun k hk => by
      rw [polyCoeff_pow_linear, natBinom_gt n k hk]; simp),
      homSum_pow_linear a b u V n, intPow_succ]

theorem homSum_fermatK (r u : Int) (s v n : Nat) :
    homSum u (Int.ofNat v) n (fermatKPoly r s n) =
      intPow (Int.ofNat s * u) n + intPow (Int.ofNat s * (Int.ofNat v - u)) n +
      intPow (r * Int.ofNat v) n := by
  let S := Int.ofNat s
  let V := Int.ofNat v
  unfold fermatKPoly
  rw [homSum_add, homSum_scale, homSum_add,
      homSum_pow_linear 0 1 u V n, homSum_pow_linear 1 (-1) u V n]
  have hconst : homSum u V n [intPow r n] = intPow (r * V) n := by
    have h0 : homSum u V 0 [intPow r n] = intPow r n := by
      simp [homSum, finSumInt, intPow]
    have hsh := homSum_shift_deg u V (P := [intPow r n]) (M := 0)
      (fun k hk => by cases k with | zero => omega | succ _ => rfl) n
    simp only [Nat.zero_add] at hsh
    rw [hsh, h0, intPow_mul r V n, Int.mul_comm]
  rw [hconst]
  have h1 : (0 : Int) * V + 1 * u = u := by omega
  have h2 : (1 : Int) * V + (-1) * u = V - u := by omega
  rw [h1, h2, Int.mul_add, ← intPow_mul S u n, ← intPow_mul S (V - u) n]

/-- Monic integer root factor theorem: `P(X) - P(a) = (X - a) Q(X)` in `ℤ[X]`. -/
def polyQuotLinear (a : Int) : IntPoly → IntPoly
  | [] => []
  | _ :: cs =>
    let q := polyQuotLinear a cs
    (polyEvalInt cs a) :: q

theorem polyQuotLinear_spec (a : Int) : ∀ P : IntPoly,
    PolyEq P (polyAdd [polyEvalInt P a] (polyMul [-a, 1] (polyQuotLinear a P)))
  | [] => fun k => by
    cases k <;> simp [polyEvalInt, polyQuotLinear, polyMul, polyAdd, polyScale]
  | c :: cs => by
    have ih := polyQuotLinear_spec a cs
    intro k
    cases k with
    | zero =>
      simp only [polyCoeff_cons_zero, polyCoeff_add, polyCoeff_mul_linear_zero,
                 polyEvalInt, polyQuotLinear]
      grind
    | succ j =>
      simp only [polyCoeff_cons_succ, polyCoeff_add]
      change polyCoeff cs j = 0 + polyCoeff (polyMul [-a, 1] (polyQuotLinear a (c :: cs))) (j + 1)
      rw [Int.zero_add]
      unfold polyQuotLinear
      cases j with
      | zero =>
        rw [polyCoeff_mul_linear_succ]
        simp only [polyCoeff_cons_zero, polyCoeff_cons_succ]
        have h0 := ih 0
        simp only [polyCoeff_add, polyCoeff_cons_zero, polyCoeff_mul_linear_zero] at h0
        omega
      | succ j' =>
        rw [polyCoeff_mul_linear_succ]
        simp only [polyCoeff_cons_succ]
        have hj := ih (j' + 1)
        simp only [polyCoeff_add, polyCoeff_cons_succ, polyCoeff_nil,
                   Int.zero_add, polyCoeff_mul_linear_succ] at hj
        exact hj

theorem intPow_strict_mono_pos {a b : Int} (ha : 0 < a) (hab : a < b) :
    ∀ n : Nat, 1 ≤ n → intPow a n < intPow b n
  | 0, h => by omega
  | 1, _ => by simp only [intPow_succ, intPow_zero, Int.mul_one]; exact hab
  | m + 2, _ => by
    have ih := intPow_strict_mono_pos ha hab (m + 1) (by omega)
    rw [intPow_succ a (m + 1), intPow_succ b (m + 1)]
    have hpos_am : 0 < intPow a (m + 1) := intPow_pos ha (m + 1)
    have hpos_bm : 0 < intPow b (m + 1) := intPow_pos (by omega) (m + 1)
    have h1 : a * intPow a (m + 1) < a * intPow b (m + 1) :=
      Int.mul_lt_mul_of_pos_left ih ha
    have h2 : a * intPow b (m + 1) < b * intPow b (m + 1) :=
      Int.mul_lt_mul_of_pos_right hab hpos_bm
    omega

theorem nat_pow_add_gt_sum {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ m : Nat,
      intPow (Int.ofNat a) (m + 2) + intPow (Int.ofNat b) (m + 2) <
        intPow (Int.ofNat (a + b)) (m + 2)
  | 0 => by
    simp only [intPow, Int.ofNat_eq_natCast]
    push_cast
    have ha_ge1 : (1 : Int) ≤ (a : Int) := by omega
    have hb_ge1 : (1 : Int) ≤ (b : Int) := by omega
    have hab : (1 : Int) ≤ (a : Int) * (b : Int) :=
      Int.mul_le_mul ha_ge1 hb_ge1 (by decide) (by omega)
    grind
  | m + 1 => by
    have ih := nat_pow_add_gt_sum ha hb m
    rw [intPow_succ (Int.ofNat (a + b)) (m + 2),
        intPow_succ (Int.ofNat a) (m + 2),
        intPow_succ (Int.ofNat b) (m + 2)]
    have ha_pos : (0 : Int) < Int.ofNat a := by simp only [Int.ofNat_eq_natCast]; omega
    have hb_pos : (0 : Int) < Int.ofNat b := by simp only [Int.ofNat_eq_natCast]; omega
    have hA_pos : 0 < intPow (Int.ofNat a) (m + 2) := intPow_pos ha_pos (m + 2)
    have hB_pos : 0 < intPow (Int.ofNat b) (m + 2) := intPow_pos hb_pos (m + 2)
    have hsum_cast : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := by
      simp only [Int.ofNat_eq_natCast]; push_cast; rfl
    rw [hsum_cast]
    have h1 : Int.ofNat a * (intPow (Int.ofNat a) (m + 2) + intPow (Int.ofNat b) (m + 2)) <
        Int.ofNat a * intPow (Int.ofNat (a + b)) (m + 2) :=
      Int.mul_lt_mul_of_pos_left ih ha_pos
    have h2 : Int.ofNat b * (intPow (Int.ofNat a) (m + 2) + intPow (Int.ofNat b) (m + 2)) <
        Int.ofNat b * intPow (Int.ofNat (a + b)) (m + 2) :=
      Int.mul_lt_mul_of_pos_left ih hb_pos
    have h3 : 0 < Int.ofNat a * intPow (Int.ofNat b) (m + 2) := Int.mul_pos ha_pos hB_pos
    have h4 : 0 < Int.ofNat b * intPow (Int.ofNat a) (m + 2) := Int.mul_pos hb_pos hA_pos
    grind

theorem nat_odd_factor_or_four_dvd : ∀ m : Nat, 3 ≤ m →
    (∃ (n q : Nat), 3 ≤ n ∧ (∃ k : Nat, n = 2 * k + 1) ∧ m = q * n) ∨
    (∃ q : Nat, 1 ≤ q ∧ m = q * 4) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm3
    by_cases hodd : m % 2 = 1
    · exact Or.inl ⟨m, 1, hm3, ⟨m / 2, by omega⟩, by omega⟩
    · have hm1_ge2 : 2 ≤ m / 2 := by omega
      have hm_eq : m = 2 * (m / 2) := by omega
      by_cases heq2 : m / 2 = 2
      · exact Or.inr ⟨1, Nat.le_refl 1, by omega⟩
      · rcases ih (m / 2) (by omega) (by omega) with ⟨n, q, hn3, hn_odd, hmq⟩ | ⟨q, hq1, hmq⟩
        · exact Or.inl ⟨n, 2 * q, hn3, hn_odd, by rw [hm_eq, hmq]; grind⟩
        · exact Or.inr ⟨2 * q, by omega, by rw [hm_eq, hmq]; grind⟩

theorem intPow_mul_exp (z : Int) (q : Nat) : ∀ n : Nat,
    intPow z (q * n) = intPow (intPow z q) n
  | 0 => by simp [intPow]
  | n + 1 => by
    have h1 : q * (n + 1) = q + q * n := by grind
    rw [h1, intPow_add, intPow_succ (intPow z q) n, intPow_mul_exp z q n]

/-- **Theorem 1 (Unconditional)**: Exact degree parity law and bidirectional rational-root
    equivalence with Fermat's Last Theorem. -/
theorem thm1_degree_and_flt_equivalence :
    (∀ (r : Int) (s n : Nat), 1 ≤ s → 2 ≤ n →
      ((∃ k : Nat, n = 2 * k) → polyDeg (fermatKPoly r s n) = n) ∧
      ((∃ k : Nat, n = 2 * k + 1) → polyDeg (fermatKPoly r s n) + 1 = n)) ∧
    ((∃ (r : Int) (s n : Nat),
        1 ≤ s ∧ 2 ≤ n ∧ r ≠ 0 ∧ r + Int.ofNat s ≠ 0 ∧
        HasRationalRoot (fermatKPoly r s n)) ↔
     (∃ (X Y Z : Int) (m : Nat),
        3 ≤ m ∧ X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
        intPow X m + intPow Y m = intPow Z m)) := by
  refine ⟨?_, ?_⟩
  · intro r s n hs hn
    rw [fermatK_deg_eq_scaledL r hs n]
    exact ⟨scaledL_deg_even r s hn, scaledL_deg_odd r hs hn⟩
  · constructor
    · -- Forward: Rational root of K_{r/s, n} -> Nonzero solution of X^n + Y^n = Z^n (n >= 3)!
      rintro ⟨r, s, n, hs, hn, hr0, hr_neg1, ⟨u, v, m, Q, hv, hm, heq⟩⟩
      let S := Int.ofNat s
      let V := Int.ofNat v
      let D := Q.length
      have hP_gt : ∀ k : Nat, n < k → polyCoeff (fermatKPoly r s n) k = 0 := by
        intro k hk
        unfold fermatKPoly
        rw [polyCoeff_add, polyCoeff_scale, polyCoeff_add,
            polyCoeff_pow_X, polyCoeff_pow_linear, polyCoeff_singleton]
        have h1 : k ≠ n := by omega
        have h2 : k ≠ 0 := by omega
        rw [natBinom_gt n k hk]
        simp only [h1, h2, ↓reduceIte]
        change intPow S n * (0 + (0 : Int) * intPow 1 (n - k) * intPow (-1) k) + 0 = 0
        grind
      have hlhs : homSum u V (n + D) (polyScale (Int.ofNat m) (fermatKPoly r s n)) =
          Int.ofNat m * (intPow V D *
            (intPow (S * u) n + intPow (S * (V - u)) n + intPow (r * V) n)) := by
        rw [homSum_scale, homSum_shift_deg u V hP_gt D, homSum_fermatK]
      have hrhs : homSum u V (n + D) (polyMul [-u, V] Q) = 0 := by
        rw [homSum_mul_linear_telescoping,
            polyCoeff_eq_zero_of_gt_length Q (n + D) (by dsimp [D]; omega)]
        simp
      have hhom := homSum_congr heq u V (n + D)
      rw [hlhs, hrhs] at hhom
      have hmV_ne : Int.ofNat m * intPow V D ≠ 0 :=
        Int.mul_ne_zero (int_ofNat_ne_zero hm) (intPow_ne_zero (int_ofNat_ne_zero hv) D)
      have hsum0 : intPow (S * u) n + intPow (S * (V - u)) n + intPow (r * V) n = 0 := by
        have hassoc : (Int.ofNat m * intPow V D) *
            (intPow (S * u) n + intPow (S * (V - u)) n + intPow (r * V) n) = 0 := by grind
        rcases Int.mul_eq_zero.mp hassoc with h1 | h2
        · exact False.elim (hmV_ne h1)
        · exact h2
      -- Rule out even n = 2 * k by strict positivity!
      have hn_odd : ∃ k : Nat, n = 2 * k + 1 := by
        by_cases hpar : n % 2 = 0
        · exfalso
          obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
          have hk1 : 1 ≤ k := by omega
          have hev_nn : ∀ z : Int, 0 ≤ intPow z (2 * k) := by
            intro z
            have hmul : 2 * k = 2 * k := rfl
            rw [intPow_mul_exp z 2 k]
            have h2 : intPow z 2 = z * z := by simp [intPow]
            rw [h2]
            by_cases hz0 : z = 0
            · subst hz0
              obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              simp [intPow]
            · have hpos : 0 < z * z := by
                have hnn := int_sq_nonneg z
                have hnz := Int.mul_ne_zero hz0 hz0
                omega
              have := intPow_pos hpos k
              omega
          have hrV_ne : r * V ≠ 0 := Int.mul_ne_zero hr0 (int_ofNat_ne_zero hv)
          have hrV_pos : 0 < intPow (r * V) (2 * k) := by
            rw [intPow_mul_exp (r * V) 2 k]
            have h2 : intPow (r * V) 2 = (r * V) * (r * V) := by simp [intPow]
            rw [h2]
            have hnn := int_sq_nonneg (r * V)
            have hnz := Int.mul_ne_zero hrV_ne hrV_ne
            exact intPow_pos (by omega) k
          rw [hk] at hsum0
          have h1 := hev_nn (S * u)
          have h2 := hev_nn (S * (V - u))
          omega
        · exact ⟨n / 2, by omega⟩
      obtain ⟨k, hk⟩ := hn_odd
      have hn3 : 3 ≤ n := by omega
      -- Helper: S^n + r^n ≠ 0 since n is odd and r + S ≠ 0!
      have hSr_ne : intPow S n + intPow r n ≠ 0 := by
        intro hsr0
        have hS_pos : 0 < S := by change 0 < (s : Int); omega
        have hSn_pos : 0 < intPow S n := intPow_pos hS_pos n
        have hr_neg : r < 0 := by
          by_contra hr_nn
          have hr_pos : 0 < r := by omega
          have := intPow_pos hr_pos n
          omega
        have hneg_r_pos : 0 < -r := by omega
        have hpow_eq : intPow (-r) n = intPow S n := by
          rw [intPow_neg r n, hk, intPow_neg_one_odd k] at *
          omega
        by_cases hlt : -r < S
        · have := intPow_strict_mono_pos hneg_r_pos hlt n (by omega); omega
        · by_cases hgt : S < -r
          · have := intPow_strict_mono_pos hS_pos hgt n (by omega); omega
          · exact hr_neg1 (by omega)
      have hV_pos : 0 < V := by change 0 < (v : Int); omega
      have hVn_ne : intPow V n ≠ 0 := intPow_ne_zero (by omega) n
      have hu_ne : u ≠ 0 := by
        intro hu0
        rw [hu0, Int.mul_zero, Int.sub_zero] at hsum0
        have h0n : intPow 0 n = 0 := by rw [hk]; simp [intPow]
        rw [h0n, Int.zero_add, intPow_mul S V n, intPow_mul r V n] at hsum0
        have hfac : (intPow S n + intPow r n) * intPow V n = 0 := by grind
        rcases Int.mul_eq_zero.mp hfac with h1 | h2
        · exact hSr_ne h1
        · exact hVn_ne h2
      have hVu_ne : V - u ≠ 0 := by
        intro hvu0
        have huv : u = V := by omega
        rw [hvu0, huv, Int.mul_zero] at hsum0
        have h0n : intPow 0 n = 0 := by rw [hk]; simp [intPow]
        rw [h0n, intPow_mul S V n, intPow_mul r V n] at hsum0
        have hfac : (intPow S n + intPow r n) * intPow V n = 0 := by grind
        rcases Int.mul_eq_zero.mp hfac with h1 | h2
        · exact hSr_ne h1
        · exact hVn_ne h2
      have hrV_nz : r * V ≠ 0 := Int.mul_ne_zero hr0 (int_ofNat_ne_zero hv)
      refine ⟨S * u, S * (V - u), -(r * V), n, hn3,
        Int.mul_ne_zero (int_ofNat_ne_zero hs) hu_ne,
        Int.mul_ne_zero (int_ofNat_ne_zero hs) hVu_ne,
        fun h => hrV_nz (by omega), ?_⟩
      rw [intPow_neg (r * V) n, hk, intPow_neg_one_odd k]
      rw [hk] at hsum0
      grind
    · -- Backward: Nonzero solution of X^m + Y^m = Z^m (m >= 3) -> Rational root of K_{r/s, n}!
      rintro ⟨X, Y, Z, m, hm3, hX, hY, hZ, hferm⟩
      rcases nat_odd_factor_or_four_dvd m hm3 with ⟨n, q, hn3, ⟨k, hk⟩, hmq⟩ | ⟨q, _hq1, hmq⟩
      · let X1 := intPow X q
        let Y1 := intPow Y q
        let Z1 := intPow Z q
        have hX1 : X1 ≠ 0 := intPow_ne_zero hX q
        have hY1 : Y1 ≠ 0 := intPow_ne_zero hY q
        have hZ1 : Z1 ≠ 0 := intPow_ne_zero hZ q
        have hf1 : intPow X1 n + intPow Y1 n = intPow Z1 n := by
          dsimp [X1, Y1, Z1]
          rw [← intPow_mul_exp X q n, ← intPow_mul_exp Y q n, ← intPow_mul_exp Z q n, ← hmq]
          exact hferm
        have hneg_odd : ∀ w : Int, intPow (-w) n = - intPow w n := by
          intro w; rw [intPow_neg w n, hk, intPow_neg_one_odd k]; omega
        -- Normalize signs to strictly positive natural numbers a, b, c >= 1!
        have hex_pos : ∃ (a b c : Nat), 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
            intPow (Int.ofNat a) n + intPow (Int.ofNat b) n = intPow (Int.ofNat c) n := by
          have to_nat : ∀ (U V W : Int), 0 < U → 0 < V → intPow U n + intPow V n = intPow W n →
              ∃ (a b c : Nat), 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
                intPow (Int.ofNat a) n + intPow (Int.ofNat b) n = intPow (Int.ofNat c) n := by
            intro U V W hU hV heqW
            have hWn_pos : 0 < intPow W n := by
              have h1 := intPow_pos hU n
              have h2 := intPow_pos hV n
              omega
            have hW : 0 < W := by
              by_contra hle
              by_cases hw0 : W = 0
              · rw [hw0, hk] at hWn_pos; simp [intPow] at hWn_pos
              · have hnegW : 0 < -W := by omega
                have := intPow_pos hnegW n
                rw [hneg_odd W] at this
                omega
            refine ⟨U.natAbs, V.natAbs, W.natAbs,
              by have := Int.natAbs_ne_zero.mpr (by omega : U ≠ 0); omega,
              by have := Int.natAbs_ne_zero.mpr (by omega : V ≠ 0); omega,
              by have := Int.natAbs_ne_zero.mpr (by omega : W ≠ 0); omega, ?_⟩
            have hU_eq : Int.ofNat U.natAbs = U := Int.ofNat_natAbs_of_nonneg (by omega)
            have hV_eq : Int.ofNat V.natAbs = V := Int.ofNat_natAbs_of_nonneg (by omega)
            have hW_eq : Int.ofNat W.natAbs = W := Int.ofNat_natAbs_of_nonneg (by omega)
            rw [hU_eq, hV_eq, hW_eq]; exact heqW
          by_cases hXp : 0 < X1
          · by_cases hYp : 0 < Y1
            · exact to_nat X1 Y1 Z1 hXp hYp hf1
            · have hYn : 0 < -Y1 := by omega
              by_cases hZp : 0 < Z1
              · exact to_nat Z1 (-Y1) X1 hZp hYn (by rw [hneg_odd Y1]; grind)
              · have hZn : 0 < -Z1 := by omega
                exact to_nat X1 (-Z1) (-Y1) hXp hZn (by rw [hneg_odd Z1, hneg_odd Y1]; grind)
          · have hXn : 0 < -X1 := by omega
            by_cases hYp : 0 < Y1
            · by_cases hZp : 0 < Z1
              · exact to_nat Z1 (-X1) Y1 hZp hXn (by rw [hneg_odd X1]; grind)
              · have hZn : 0 < -Z1 := by omega
                exact to_nat Y1 (-Z1) (-X1) hYp hZn (by rw [hneg_odd Z1, hneg_odd X1]; grind)
            · have hYn : 0 < -Y1 := by omega
              exact to_nat (-X1) (-Y1) (-Z1) hXn hYn
                (by rw [hneg_odd X1, hneg_odd Y1, hneg_odd Z1]; grind)
        obtain ⟨a, b, c, ha1, hb1, hc1, habc⟩ := hex_pos
        let s := a + b
        let r := - Int.ofNat c
        have hs1 : 1 ≤ s := by omega
        have hr0 : r ≠ 0 := by dsimp [r]; have := int_ofNat_ne_zero hc1; omega
        have hr_neg1 : r + Int.ofNat s ≠ 0 := by
          intro hsum0
          have hcs : Int.ofNat c = Int.ofNat (a + b) := by
            dsimp [r, s] at hsum0
            simp only [Int.ofNat_eq_natCast] at hsum0 ⊢
            omega
          obtain ⟨m0, rfl⟩ : ∃ m0, n = m0 + 2 := ⟨n - 2, by omega⟩
          have hlt := nat_pow_add_gt_sum ha1 hb1 m0
          rw [← hcs] at hlt
          omega
        -- Evaluate scaledLPoly r s n at Int.ofNat a: a^n + (s - a)^n + (-c)^n = a^n + b^n - c^n = 0!
        have heval0 : polyEvalInt (scaledLPoly r s n) (Int.ofNat a) = 0 := by
          unfold scaledLPoly
          simp only [polyEvalInt_add, polyEvalInt_pow, polyEvalInt]
          have h1 : (0 : Int) + Int.ofNat a * (1 + Int.ofNat a * 0) = Int.ofNat a := by grind
          have h2 : Int.ofNat s + Int.ofNat a * (-1 + Int.ofNat a * 0) = Int.ofNat b := by
            dsimp [s]; omega
          have h3 : intPow r n + Int.ofNat a * 0 = - intPow (Int.ofNat c) n := by
            change intPow (- Int.ofNat c) n + Int.ofNat a * 0 = - intPow (Int.ofNat c) n
            rw [hneg_odd (Int.ofNat c)]; omega
          rw [h1, h2, h3]
          omega
        let QL := polyQuotLinear (Int.ofNat a) (scaledLPoly r s n)
        have hL_fac : PolyEq (scaledLPoly r s n) (polyMul [- Int.ofNat a, 1] QL) := by
          apply PolyEq.trans (polyQuotLinear_spec (Int.ofNat a) (scaledLPoly r s n))
          rw [heval0]
          intro idx
          rw [polyCoeff_add]
          cases idx <;> simp [QL]
        -- Compose with [0, Int.ofNat s]!
        have hK_fac : PolyEq (polyScale (Int.ofNat 1) (fermatKPoly r s n))
            (polyMul [- Int.ofNat a, Int.ofNat s] (polyComp QL [0, Int.ofNat s])) := by
          have hs1_mul : PolyEq (polyScale (Int.ofNat 1) (fermatKPoly r s n)) (fermatKPoly r s n) := by
            intro idx; rw [polyCoeff_scale]; change (1 : Int) * _ = _; omega
          apply PolyEq.trans hs1_mul
          apply PolyEq.trans (PolyEq.symm (scaledL_comp_eq_fermatK r s n))
          apply PolyEq.trans (polyComp_congr_left [0, Int.ofNat s] hL_fac)
          apply PolyEq.trans (polyComp_mul [- Int.ofNat a, 1] QL [0, Int.ofNat s])
          apply PolyEq.mul_left
          intro idx
          cases idx with
          | zero => simp [polyComp, polyAdd, polyMul, polyScale]
          | succ j1 =>
            cases j1 with
            | zero => simp [polyComp, polyAdd, polyMul, polyScale]
            | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
        exact ⟨r, s, n, hs1, by omega, hr0, hr_neg1,
          ⟨Int.ofNat a, s, 1, polyComp QL [0, Int.ofNat s], hs1, Nat.le_refl 1, hK_fac⟩⟩
      · exfalso
        have hXq : intPow X q ≠ 0 := intPow_ne_zero hX q
        have hYq : intPow Y q ≠ 0 := intPow_ne_zero hY q
        have hZq : intPow Z q ≠ 0 := intPow_ne_zero hZ q
        rw [hmq, intPow_mul_exp X q 4, intPow_mul_exp Y q 4, intPow_mul_exp Z q 4] at hferm
        exact int_quartic_fermat_no_solution hXq hYq hZq hferm

/-! ### Proof of Theorem 5: Even Exponents with Arbitrary `v_2(a) ≤ -1` -/

/-- **Theorem 5 (Unconditional)**: `K_{a, n}` is `ℚ`-irreducible for all even `n ≥ 2` and all
    `a = r / s` with `2 ∤ r` and `2 ∣ s`. -/
theorem thm5_even_neg_two_adic {r : Int} {s n : Nat} (hs : 1 ≤ s)
    (hn : 2 ≤ n) (heven_n : ∃ k : Nat, n = 2 * k)
    (hodd_r : ¬ (Int.ofNat 2 ∣ r)) (heven_s : 2 ∣ s) :
    IsIrreducibleQPoly (fermatKPoly r s n) := by
  rw [fermatK_irreducible_iff_scaledL r hs n]
  have hdeg := scaledL_deg_even r s hn heven_n
  obtain ⟨m, hm⟩ := heven_n
  have htop2 : polyCoeff (scaledLPoly r s n) n = 2 := by
    rw [scaledL_coeff_top r s (by omega), hm, intPow_neg_one_even m]; rfl
  have h2_S : Int.ofNat 2 ∣ Int.ofNat s := by
    rw [int_dvd_iff_natAbs_dvd]; exact heven_s
  apply irreducible_of_reverse_eisenstein isNatPrime_two (by omega : 1 ≤ n) hdeg
  · -- p = 2 does not divide L_0 = S^n + r^n
    rw [scaledL_coeff_zero r s (by omega)]
    rintro ⟨q, hq⟩
    obtain ⟨qs, hqs⟩ := h2_S
    have hSn_2 : Int.ofNat 2 ∣ intPow (Int.ofNat s) n := by
      obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hn', intPow_succ, hqs]
      exact ⟨qs * intPow (Int.ofNat s) n', by grind⟩
    obtain ⟨qsn, hqsn⟩ := hSn_2
    have hrn_2 : Int.ofNat 2 ∣ intPow r n := ⟨q - qsn, by grind⟩
    exact hodd_r (int_prime_dvd_pow isNatPrime_two n hrn_2)
  · -- p = 2 divides L_k for 1 <= k <= n
    intro k hk1 hk2
    by_cases heq : k = n
    · subst heq; rw [htop2]; exact ⟨1, by decide⟩
    · rw [scaledL_coeff_mid r s hk1 (by omega)]
      obtain ⟨qs, hqs⟩ := h2_S
      obtain ⟨t, ht⟩ : ∃ t, n - k = t + 1 := ⟨n - k - 1, by omega⟩
      rw [ht, intPow_succ, hqs]
      exact ⟨Int.ofNat (natBinom n k) * (qs * intPow (Int.ofNat s) t) * intPow (-1) k, by grind⟩
  · -- 4 does not divide L_n = 2
    rw [htop2]
    rintro ⟨q, hq⟩
    change (2 : Int) = 4 * q at hq
    omega

/-! ### Proof of Theorem 6: Full Dumas Single-Segment Newton-Polygon Criterion for Odd `n` -/

/-- **Theorem 6 (Unconditional)**: Full Dumas single-segment Newton-polygon `ℚ`-irreducibility
    for odd `n ≥ 3`, `p ∤ n`, `s = p^e * s0` (`e ≥ 1, p ∤ r, p ∤ s0`), `gcd(e, n - 1) = 1`. -/
theorem thm6_odd_dumas_newton {r : Int} {s n p e s0 n1 : Nat}
    (hs : s = natPow p e * s0) (hs0 : 1 ≤ s0) (he : 1 ≤ e)
    (hn : 3 ≤ n) (hodd_n : ∃ k : Nat, n = 2 * k + 1) (hn1 : n1 + 1 = n)
    (hp : IsNatPrime p) (hp_n : ¬ (p ∣ n))
    (hp_r : ¬ (Int.ofNat p ∣ r)) (hp_s0 : ¬ (p ∣ s0))
    (hcop_en : ∀ d : Nat, d ∣ e → d ∣ n1 → d = 1) :
    IsIrreducibleQPoly (fermatKPoly r s n) := by
  have hpe_pos : 1 ≤ natPow p e := natPow_pos (by have := hp.1; omega) e
  have hs_pos : 1 ≤ s := by
    rw [hs]
    exact show 1 * 1 ≤ natPow p e * s0 from Nat.mul_le_mul hpe_pos hs0
  rw [fermatK_irreducible_iff_scaledL r hs_pos n]
  have hdeg_L : polyDeg (scaledLPoly r s n) = n1 := by
    have h1 := scaledL_deg_odd r hs_pos (by omega : 2 ≤ n) hodd_n
    omega
  have hcop : Nat.Coprime e n1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact hcop_en (Nat.gcd e n1) (Nat.gcd_dvd_left e n1) (Nat.gcd_dvd_right e n1)
  have hpred_eq : polyCoeff (scaledLPoly r s n) n1 = Int.ofNat n * Int.ofNat s := by
    have h1 : n - 1 = n1 := by omega
    rw [← h1]
    exact scaledL_coeff_pred_odd r s hn hodd_n
  have htop_ne : polyCoeff (scaledLPoly r s n) n1 ≠ 0 := by
    rw [hpred_eq]
    exact Int.mul_ne_zero (int_ofNat_ne_zero (by omega)) (int_ofNat_ne_zero hs_pos)
  have htop_vp : intVp p (polyCoeff (scaledLPoly r s n) n1) = e := by
    apply intVp_eq_of_decomp hp htop_ne
    · rw [hpred_eq, hs, int_dvd_iff_natAbs_dvd]
      have habs : (Int.ofNat n * Int.ofNat (natPow p e * s0)).natAbs = natPow p e * (n * s0) := by
        change n * (natPow p e * s0) = natPow p e * (n * s0)
        grind
      rw [habs]
      exact ⟨n * s0, rfl⟩
    · rw [hpred_eq, hs, int_dvd_iff_natAbs_dvd]
      have habs : (Int.ofNat n * Int.ofNat (natPow p e * s0)).natAbs = natPow p e * (n * s0) := by
        change n * (natPow p e * s0) = natPow p e * (n * s0)
        grind
      rw [habs, natPow_succ]
      rintro ⟨q, hq⟩
      have heq_mul : natPow p e * (n * s0) = natPow p e * (p * q) := by rw [hq]; grind
      have hns0 : n * s0 = p * q := Nat.eq_of_mul_eq_mul_left (by omega) heq_mul
      rcases prime_dvd_mul hp ⟨q, hns0⟩ with h1 | h2
      · exact hp_n h1
      · exact hp_s0 h2
  refine irreducible_of_dumas_single_segment hp (by omega : 1 ≤ n1) hdeg_L he hcop ?_ htop_ne htop_vp ?_
  · -- p ∤ L_0 = S^n + r^n
    rw [scaledL_coeff_zero r s (by omega)]
    rintro ⟨q, hq⟩
    have hp_S : Int.ofNat p ∣ Int.ofNat s := by
      rw [int_dvd_iff_natAbs_dvd]
      have habs : (Int.ofNat s).natAbs = s := rfl
      rw [habs, hs]
      obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [he', natPow_succ]
      exact ⟨natPow p e' * s0, by grind⟩
    obtain ⟨qs, hqs⟩ := hp_S
    have hp_Sn : Int.ofNat p ∣ intPow (Int.ofNat s) n := by
      obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hn', intPow_succ, hqs]
      exact ⟨qs * intPow (Int.ofNat s) n', by grind⟩
    obtain ⟨qsn, hqsn⟩ := hp_Sn
    exact hp_r (int_prime_dvd_pow hp n ⟨q - qsn, by grind⟩)
  · -- Interior points 1 <= k < n1 satisfy v_p(L_k) >= 2 * e, so k * e < n1 * 2 * e <= n1 * v_p(L_k)!
    intro k hk1 hk2 hnz
    have hdvd_2e : Int.ofNat (natPow p (e + e)) ∣ polyCoeff (scaledLPoly r s n) k := by
      rw [scaledL_coeff_mid r s hk1 (by omega)]
      obtain ⟨t, ht⟩ : ∃ t, n - k = t + 2 := ⟨n - k - 2, by omega⟩
      rw [ht, intPow_succ, intPow_succ]
      have hs_pe : Int.ofNat s = Int.ofNat (natPow p e) * Int.ofNat s0 := by
        rw [hs]; rfl
      rw [hs_pe, natPow_add p e e]
      have hpe_mul : Int.ofNat (natPow p e * natPow p e) =
          Int.ofNat (natPow p e) * Int.ofNat (natPow p e) := rfl
      rw [hpe_mul]
      refine ⟨Int.ofNat (natBinom n k) *
        (Int.ofNat s0 * Int.ofNat s0 * intPow (Int.ofNat (natPow p e) * Int.ofNat s0) t) *
        intPow (-1) k, ?_⟩
      grind
    have hvp_ge := intVp_ge_of_dvd hp hnz hdvd_2e
    have h1 : k * e < n1 * e := Nat.mul_lt_mul_of_pos_right hk2 (by omega)
    have h2 : n1 * e < n1 * (e + e) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h3 : n1 * (e + e) ≤ n1 * intVp p (polyCoeff (scaledLPoly r s n) k) :=
      Nat.mul_le_mul_left n1 hvp_ge
    omega

/-! ### Fermat's Little Theorem, Frobenius Congruences, and Proofs of Theorems 7, 8, 9 -/

theorem polyEvalInt_dvd_of_coeff_dvd {d : Int} : ∀ (P : IntPoly),
    (∀ k : Nat, d ∣ polyCoeff P k) → ∀ x : Int, d ∣ polyEvalInt P x
  | [], _, _ => ⟨0, by simp [polyEvalInt]⟩
  | c :: cs, hd, x => by
    obtain ⟨q0, hq0⟩ := hd 0
    change c = d * q0 at hq0
    obtain ⟨q1, hq1⟩ := polyEvalInt_dvd_of_coeff_dvd cs (fun k => hd (k + 1)) x
    simp only [polyEvalInt]
    change d ∣ c + x * polyEvalInt cs x
    rw [hq0, hq1]
    exact ⟨q0 + x * q1, by grind⟩

theorem intPow_one_all : ∀ m : Nat, intPow 1 m = 1
  | 0 => rfl
  | m + 1 => by rw [intPow_succ, Int.one_mul, intPow_one_all m]

theorem polyEvalInt_neg (y : Int) : ∀ L : IntPoly,
    polyEvalInt (polyNeg L) y = - polyEvalInt L y
  | [] => by simp [polyNeg, polyEvalInt]
  | a :: as => by
    simp only [polyNeg, polyEvalInt, polyEvalInt_neg y as]
    grind

theorem int_fermat_step {p : Nat} (hp : IsNatPrime p) (x : Int) :
    Int.ofNat p ∣ (intPow (1 + x) p - intPow x p - 1) := by
  let Q := polySub (polySub (polyPow [1, 1] p) (polyPow [0, 1] p)) [1]
  have hdvd : Int.ofNat p ∣ polyEvalInt Q x := by
    apply polyEvalInt_dvd_of_coeff_dvd Q _ x
    intro k
    dsimp [Q]
    rw [polyCoeff_sub, polyCoeff_sub, polyCoeff_pow_linear, polyCoeff_pow_X, polyCoeff_singleton]
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (0 : Nat) ≠ p := by have := hp.1; omega
      simp only [hne, ↓reduceIte, natBinom_zero_right, intPow_zero]
      rw [Nat.sub_zero, intPow_one_all p]
      exact ⟨0, by simp⟩
    · by_cases hkp : k = p
      · rw [hkp] at hk0 ⊢
        simp only [hk0, ↓reduceIte, natBinom_self, Nat.sub_self, intPow_zero]
        rw [intPow_one_all p]
        exact ⟨0, by simp⟩
      · by_cases hlt : k < p
        · simp only [hk0, hkp, ↓reduceIte]
          obtain ⟨q, hq⟩ := prime_dvd_natBinom hp (by omega) hlt
          have hbin : Int.ofNat (natBinom p k) = Int.ofNat p * Int.ofNat q := by rw [hq]; rfl
          rw [hbin]
          exact ⟨Int.ofNat q * intPow 1 (p - k) * intPow 1 k, by grind⟩
        · simp only [hk0, hkp, ↓reduceIte]
          rw [natBinom_gt p k (by omega)]
          exact ⟨0, by simp⟩
  have hev_sub : ∀ (A B : IntPoly) (y : Int),
      polyEvalInt (polySub A B) y = polyEvalInt A y - polyEvalInt B y := by
    intro A B y
    unfold polySub
    rw [polyEvalInt_add, polyEvalInt_neg]
    omega
  dsimp [Q] at hdvd
  rw [hev_sub, hev_sub, polyEvalInt_pow, polyEvalInt_pow] at hdvd
  simp only [polyEvalInt] at hdvd
  have h1 : 1 + x * (1 + x * 0) = 1 + x := by grind
  have h2 : 0 + x * (1 + x * 0) = x := by grind
  have h3 : 1 + x * 0 = 1 := by grind
  rw [h1, h2, h3] at hdvd
  exact hdvd

theorem int_fermat_little_nat {p : Nat} (hp : IsNatPrime p) : ∀ n : Nat,
    Int.ofNat p ∣ (intPow (Int.ofNat n) p - Int.ofNat n)
  | 0 => by
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
    rw [hp']
    exact ⟨0, by simp [intPow]⟩
  | n + 1 => by
    obtain ⟨q1, hq1⟩ := int_fermat_little_nat hp n
    obtain ⟨q2, hq2⟩ := int_fermat_step hp (Int.ofNat n)
    have h1 : Int.ofNat (n + 1) = 1 + Int.ofNat n := by
      simp only [Int.ofNat_eq_natCast]; push_cast; omega
    rw [h1]
    exact ⟨q1 + q2, by grind⟩

theorem int_fermat_little {p : Nat} (hp : IsNatPrime p) (z : Int) :
    Int.ofNat p ∣ (intPow z p - z) := by
  cases z with
  | ofNat n => exact int_fermat_little_nat hp n
  | negSucc n =>
    have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
    change Int.ofNat p ∣ (intPow (Int.negSucc n) p - Int.negSucc n)
    rw [hneg, intPow_neg (Int.ofNat (n + 1)) p]
    obtain ⟨q, hq⟩ := int_fermat_little_nat hp (n + 1)
    by_cases hp2 : p = 2
    · subst hp2
      change (2 : Int) ∣ (intPow (-1) 2 * intPow (Int.ofNat (n + 1)) 2 - (- Int.ofNat (n + 1)))
      have h1 : intPow (-1) 2 = 1 := rfl
      rw [h1, Int.one_mul]
      exact ⟨q + Int.ofNat (n + 1), by grind⟩
    · have hp_odd : p % 2 = 1 := by
        by_contra hev
        rcases hp.2 2 ⟨p / 2, by omega⟩ with h1 | h2 <;> omega
      obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      have h1 : intPow (-1) p = -1 := by rw [hk]; exact intPow_neg_one_odd k
      rw [h1]
      exact ⟨-q, by grind⟩

/-- **Theorem 7 (Unconditional)**: Odd-prime exponent `ℚ`-irreducibility across all `p`-integral
    parameters `a = r / s` with `p ∤ s` and `p ∤ (r + s)`. -/
theorem thm7_odd_prime_exponent {r : Int} {s p : Nat} (hs : 1 ≤ s)
    (hp : IsNatPrime p) (hodd_p : ∃ k : Nat, p = 2 * k + 1)
    (hp_s : ¬ (p ∣ s)) (hp_sum : ¬ (Int.ofNat p ∣ (r + Int.ofNat s))) :
    IsIrreducibleQPoly (fermatKPoly r s p) := by
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hodd_p; have := hp.1; omega
  rw [fermatK_irreducible_iff_scaledL r hs p]
  have hdeg : polyDeg (scaledLPoly r s p) = p - 1 := by
    have h1 := scaledL_deg_odd r hs (by omega : 2 ≤ p) hodd_p
    omega
  apply irreducible_of_reverse_eisenstein hp (by omega : 1 ≤ p - 1) hdeg
  · -- p ∤ L_0 = S^p + r^p = (S^p - S) + (r^p - r) + (r + S)
    rw [scaledL_coeff_zero r s (by omega)]
    rintro ⟨q, hq⟩
    obtain ⟨qS, hqS⟩ := int_fermat_little hp (Int.ofNat s)
    obtain ⟨qr, hqr⟩ := int_fermat_little hp r
    exact hp_sum ⟨q - qS - qr, by grind⟩
  · -- p ∣ L_k for 1 <= k <= p - 1
    intro k hk1 hk2
    rw [scaledL_coeff_mid r s hk1 (by omega)]
    obtain ⟨q, hq⟩ := prime_dvd_natBinom hp hk1 (by omega)
    have hbin : Int.ofNat (natBinom p k) = Int.ofNat p * Int.ofNat q := by rw [hq]; rfl
    rw [hbin]
    exact ⟨Int.ofNat q * intPow (Int.ofNat s) (p - k) * intPow (-1) k, by grind⟩
  · -- p^2 ∤ L_{p - 1} = p * s
    rw [scaledL_coeff_pred_odd r s hp3 hodd_p, int_dvd_iff_natAbs_dvd]
    have habs : (Int.ofNat p * Int.ofNat s).natAbs = p * s := rfl
    rw [habs]
    rintro ⟨q, hq⟩
    have hmul : p * s = p * (p * q) := by rw [hq]; grind
    have hs_eq : s = p * q := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    exact hp_s ⟨q, hs_eq⟩

/-! ### Polynomial Congruences `PolyModEq` & Proof of Theorem 8 -/

def PolyModEq (m : Int) (P Q : IntPoly) : Prop :=
  ∀ k : Nat, m ∣ (polyCoeff P k - polyCoeff Q k)

theorem PolyModEq.refl (m : Int) (P : IntPoly) : PolyModEq m P P :=
  fun k => ⟨0, by simp⟩

theorem PolyModEq.symm {m : Int} {P Q : IntPoly} (h : PolyModEq m P Q) : PolyModEq m Q P := by
  intro k; obtain ⟨q, hq⟩ := h k; exact ⟨-q, by grind⟩

theorem PolyModEq.trans {m : Int} {P Q R : IntPoly}
    (h1 : PolyModEq m P Q) (h2 : PolyModEq m Q R) : PolyModEq m P R := by
  intro k
  obtain ⟨q1, hq1⟩ := h1 k
  obtain ⟨q2, hq2⟩ := h2 k
  exact ⟨q1 + q2, by grind⟩

theorem PolyModEq.of_PolyEq (m : Int) {P Q : IntPoly} (h : PolyEq P Q) : PolyModEq m P Q := by
  intro k; rw [h k]; exact ⟨0, by simp⟩

theorem PolyModEq.add {m : Int} {A1 A2 B1 B2 : IntPoly}
    (hA : PolyModEq m A1 A2) (hB : PolyModEq m B1 B2) :
    PolyModEq m (polyAdd A1 B1) (polyAdd A2 B2) := by
  intro k
  rw [polyCoeff_add, polyCoeff_add]
  obtain ⟨qa, hqa⟩ := hA k
  obtain ⟨qb, hqb⟩ := hB k
  exact ⟨qa + qb, by grind⟩

theorem PolyModEq.mul {m : Int} {A1 A2 B1 B2 : IntPoly}
    (hA : PolyModEq m A1 A2) (hB : PolyModEq m B1 B2) :
    PolyModEq m (polyMul A1 B1) (polyMul A2 B2) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  have hdiff : finSumInt (k + 1) (fun i => polyCoeff A1 i * polyCoeff B1 (k - i)) -
      finSumInt (k + 1) (fun i => polyCoeff A2 i * polyCoeff B2 (k - i)) =
      finSumInt (k + 1) (fun i =>
        polyCoeff A1 i * polyCoeff B1 (k - i) - polyCoeff A2 i * polyCoeff B2 (k - i)) := by
    have hsum : finSumInt (k + 1) (fun i =>
        (polyCoeff A1 i * polyCoeff B1 (k - i) - polyCoeff A2 i * polyCoeff B2 (k - i)) +
        polyCoeff A2 i * polyCoeff B2 (k - i)) =
        finSumInt (k + 1) (fun i => polyCoeff A1 i * polyCoeff B1 (k - i)) := by
      apply finSumInt_congr; intro i _; omega
    rw [finSumInt_add] at hsum
    omega
  rw [hdiff]
  apply finSumInt_dvd
  intro i _
  obtain ⟨qa, hqa⟩ := hA i
  obtain ⟨qb, hqb⟩ := hB (k - i)
  refine ⟨qa * polyCoeff B1 (k - i) + polyCoeff A2 i * qb, ?_⟩
  grind

theorem PolyModEq.pow {m : Int} {A B : IntPoly} (h : PolyModEq m A B) :
    ∀ n : Nat, PolyModEq m (polyPow A n) (polyPow B n)
  | 0 => PolyModEq.refl m [1]
  | n + 1 => PolyModEq.mul h (PolyModEq.pow h n)

theorem polyComp_sub (A B Q : IntPoly) :
    PolyEq (polyComp (polySub A B) Q) (polySub (polyComp A Q) (polyComp B Q)) := by
  unfold polySub
  apply PolyEq.trans (polyComp_add A (polyNeg B) Q)
  apply PolyEq.add_congr (PolyEq.refl _)
  have hneg : PolyEq (polyNeg B) (polyScale (-1) B) := by
    intro k; rw [polyCoeff_neg, polyCoeff_scale]; omega
  apply PolyEq.trans (polyComp_congr_left Q hneg)
  apply PolyEq.trans (polyComp_scale (-1) B Q)
  intro k; rw [polyCoeff_scale, polyCoeff_neg]; omega

theorem polyCoeff_dvd_comp {m : Int} : ∀ (D : IntPoly) (Q : IntPoly),
    (∀ k : Nat, m ∣ polyCoeff D k) → ∀ k : Nat, m ∣ polyCoeff (polyComp D Q) k
  | [], _, _, k => ⟨0, by simp [polyComp]⟩
  | c :: cs, Q, hd, k => by
    rw [polyComp_cons, polyCoeff_add]
    have hc : m ∣ polyCoeff [c] k := by
      cases k with
      | zero => exact hd 0
      | succ _ => exact ⟨0, by simp⟩
    have hmul : m ∣ polyCoeff (polyMul Q (polyComp cs Q)) k := by
      rw [polyCoeff_mul]
      apply finSumInt_dvd
      intro i _
      obtain ⟨q, hq⟩ := polyCoeff_dvd_comp cs Q (fun j => hd (j + 1)) (k - i)
      exact ⟨polyCoeff Q i * q, by rw [hq]; grind⟩
    obtain ⟨q1, hq1⟩ := hc
    obtain ⟨q2, hq2⟩ := hmul
    exact ⟨q1 + q2, by rw [hq1, hq2, Int.mul_add]⟩

theorem PolyModEq.comp_left {m : Int} {A B : IntPoly} (Q : IntPoly)
    (h : PolyModEq m A B) : PolyModEq m (polyComp A Q) (polyComp B Q) := by
  intro k
  have hdvd := polyCoeff_dvd_comp (polySub A B) Q (fun j => by rw [polyCoeff_sub]; exact h j) k
  rw [polyComp_sub A B Q k, polyCoeff_sub] at hdvd
  exact hdvd

theorem polyPow_add (P : IntPoly) : ∀ m n : Nat,
    PolyEq (polyPow P (m + n)) (polyMul (polyPow P m) (polyPow P n))
  | 0, n => by
    simp only [Nat.zero_add, polyPow]
    apply PolyEq.symm
    apply PolyEq.trans (polyMul_const_left 1 (polyPow P n))
    intro k; rw [polyCoeff_scale, Int.one_mul]
  | m + 1, n => by
    rw [Nat.succ_add,
        show polyPow P (m + n + 1) = polyMul P (polyPow P (m + n)) from rfl,
        show polyPow P (m + 1) = polyMul P (polyPow P m) from rfl]
    exact PolyEq.trans (PolyEq.mul_right P (polyPow_add P m n))
      (PolyEq.symm (polyMul_assoc P (polyPow P m) (polyPow P n)))

theorem polyPow_mul (P : IntPoly) (m : Nat) : ∀ n : Nat,
    PolyEq (polyPow P (m * n)) (polyPow (polyPow P m) n)
  | 0 => PolyEq.refl [1]
  | n + 1 => by
    have h1 : m * (n + 1) = m + m * n := by grind
    rw [h1,
        show polyPow (polyPow P m) (n + 1) =
             polyMul (polyPow P m) (polyPow (polyPow P m) n) from rfl]
    apply PolyEq.trans (polyPow_add P m (m * n))
    exact PolyEq.mul_right (polyPow P m) (polyPow_mul P m n)

theorem frob_linear_prime {p : Nat} (hp : IsNatPrime p) (a b : Int) :
    PolyModEq (Int.ofNat p) (polyPow [a, b] p)
      (polyAdd [a] (polyScale b (polyPow [0, 1] p))) := by
  intro k
  rw [polyCoeff_pow_linear, polyCoeff_add, polyCoeff_singleton, polyCoeff_scale, polyCoeff_pow_X]
  by_cases hk0 : k = 0
  · subst hk0
    have hne : (0 : Nat) ≠ p := by have := hp.1; omega
    simp only [hne, ↓reduceIte, natBinom_zero_right, Nat.sub_zero, intPow_zero, Int.mul_zero,
               Int.add_zero]
    change Int.ofNat p ∣ ((1 : Int) * intPow a p * 1 - a)
    have h1 : (1 : Int) * intPow a p * 1 - a = intPow a p - a := by omega
    rw [h1]
    exact int_fermat_little hp a
  · by_cases hkp : k = p
    · rw [hkp] at hk0 ⊢
      simp only [hk0, ↓reduceIte, natBinom_self, Nat.sub_self, intPow_zero, Int.zero_add, Int.mul_one]
      change Int.ofNat p ∣ ((1 : Int) * 1 * intPow b p - b)
      have h1 : (1 : Int) * 1 * intPow b p - b = intPow b p - b := by omega
      rw [h1]
      exact int_fermat_little hp b
    · by_cases hlt : k < p
      · simp only [hk0, hkp, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.sub_zero]
        obtain ⟨q, hq⟩ := prime_dvd_natBinom hp (by omega) hlt
        have hbin : Int.ofNat (natBinom p k) = Int.ofNat p * Int.ofNat q := by rw [hq]; rfl
        rw [hbin]
        exact ⟨Int.ofNat q * intPow a (p - k) * intPow b k, by grind⟩
      · simp only [hk0, hkp, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.sub_zero]
        rw [natBinom_gt p k (by omega)]
        exact ⟨0, by simp⟩

theorem polyComp_linear_monom (a b : Int) (M : Nat) :
    PolyEq (polyComp [a, b] (polyPow [0, 1] M))
           (polyAdd [a] (polyScale b (polyPow [0, 1] M))) := by
  intro k
  change polyCoeff (polyAdd [a] (polyMul (polyPow [0, 1] M)
           (polyAdd [b] (polyMul (polyPow [0, 1] M) [])))) k =
         polyCoeff (polyAdd [a] (polyScale b (polyPow [0, 1] M))) k
  rw [polyCoeff_add, polyCoeff_add]
  congr 1
  have h1 : PolyEq (polyAdd [b] (polyMul (polyPow [0, 1] M) [])) [b] := by
    intro idx
    rw [polyCoeff_add, polyMul_nil_right (polyPow [0, 1] M) idx, polyCoeff_nil, Int.add_zero]
  rw [PolyEq.mul_right (polyPow [0, 1] M) h1 k,
      polyMul_comm (polyPow [0, 1] M) [b] k,
      polyMul_const_left b (polyPow [0, 1] M) k]

theorem polyComp_X_pow (M p : Nat) :
    PolyEq (polyComp (polyPow [0, 1] p) (polyPow [0, 1] M))
           (polyPow [0, 1] (M * p)) := by
  apply PolyEq.trans (polyComp_pow [0, 1] p (polyPow [0, 1] M))
  have hl : PolyEq (polyComp [0, 1] (polyPow [0, 1] M)) (polyPow [0, 1] M) := by
    apply PolyEq.trans (polyComp_linear_monom 0 1 M)
    intro k
    rw [polyCoeff_add, polyCoeff_singleton, polyCoeff_scale, Int.one_mul]
    cases k <;> simp
  exact PolyEq.trans (polyPow_congr hl p) (PolyEq.symm (polyPow_mul [0, 1] M p))

/-- Iterated Linear Frobenius Congruence: `(a + b X)^(p^k) ≡ a + b X^(p^k) (mod p)`. -/
theorem frob_linear_prime_pow {p : Nat} (hp : IsNatPrime p) (a b : Int) :
    ∀ k : Nat,
      PolyModEq (Int.ofNat p) (polyPow [a, b] (natPow p k))
        (polyAdd [a] (polyScale b (polyPow [0, 1] (natPow p k))))
  | 0 => by
    simp only [natPow_zero]
    apply PolyModEq.of_PolyEq
    intro idx
    cases idx with
    | zero => simp [polyPow, polyMul, polyAdd, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyPow, polyMul, polyAdd, polyScale]
      | succ j2 => simp [polyPow, polyMul, polyAdd, polyScale]
  | k + 1 => by
    let M := natPow p k
    have hmul_exp : natPow p (k + 1) = M * p := Nat.mul_comm p M
    rw [hmul_exp]
    apply PolyModEq.trans (PolyModEq.of_PolyEq _ (polyPow_mul [a, b] M p))
    apply PolyModEq.trans (PolyModEq.pow (frob_linear_prime_pow hp a b k) p)
    apply PolyModEq.trans (PolyModEq.of_PolyEq _
      (polyPow_congr (PolyEq.symm (polyComp_linear_monom a b M)) p))
    apply PolyModEq.trans (PolyModEq.of_PolyEq _
      (PolyEq.symm (polyComp_pow [a, b] p (polyPow [0, 1] M))))
    apply PolyModEq.trans (PolyModEq.comp_left (polyPow [0, 1] M) (frob_linear_prime hp a b))
    apply PolyModEq.of_PolyEq
    apply PolyEq.trans (polyComp_add [a] (polyScale b (polyPow [0, 1] p)) (polyPow [0, 1] M))
    apply PolyEq.add_congr
    · intro idx
      change polyCoeff (polyAdd [a] (polyMul (polyPow [0, 1] M) [])) idx = polyCoeff [a] idx
      rw [polyCoeff_add, polyMul_nil_right _ idx, polyCoeff_nil, Int.add_zero]
    · apply PolyEq.trans (polyComp_scale b (polyPow [0, 1] p) (polyPow [0, 1] M))
      exact PolyEq.scale_congr b (polyComp_X_pow M p)

theorem isNatPrime_three : IsNatPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hpos : 1 ≤ d := by
    by_contra h0
    have hz : d = 0 := by omega
    obtain ⟨k, hk⟩ := hd
    rw [hz, Nat.zero_mul] at hk
    omega
  by_cases hd2 : d = 2
  · subst hd2; obtain ⟨k, hk⟩ := hd; omega
  · omega

theorem int_not_dvd3_pow6_mod9 {z : Int} (hz : ¬ (Int.ofNat 3 ∣ z)) :
    (9 : Int) ∣ (intPow z 6 - 1) := by
  let q := z / 3
  let r0 := z % 3
  have hdiv : z = 3 * q + r0 := by dsimp [q, r0]; omega
  have hr_bounds : 0 ≤ r0 ∧ r0 < 3 := by dsimp [r0]; omega
  have hr_ne0 : r0 ≠ 0 := by
    intro h0
    apply hz
    rw [hdiv, h0, Int.add_zero]
    exact ⟨q, rfl⟩
  have hr_cases : r0 = 1 ∨ r0 = 2 := by omega
  have hp6 : ∀ w : Int, intPow w 6 = w * w * w * w * w * w := by
    intro w; simp only [intPow]; grind
  rw [hp6, hdiv]
  rcases hr_cases with hr1 | hr2
  · rw [hr1]
    refine ⟨81 * (q * q * q * q * q * q) + 162 * (q * q * q * q * q) +
            135 * (q * q * q * q) + 60 * (q * q * q) + 15 * (q * q) + 2 * q, ?_⟩
    grind
  · rw [hr2]
    -- Write 3q + 2 = 3(q + 1) - 1!
    let q1 := q + 1
    have hq1 : 3 * q + 2 = 3 * q1 - 1 := by dsimp [q1]; omega
    rw [hq1]
    refine ⟨81 * (q1 * q1 * q1 * q1 * q1 * q1) - 162 * (q1 * q1 * q1 * q1 * q1) +
            135 * (q1 * q1 * q1 * q1) - 60 * (q1 * q1 * q1) + 15 * (q1 * q1) - 2 * q1, ?_⟩
    grind

theorem int_not_dvd3_pow6m_mod9 {z : Int} (hz : ¬ (Int.ofNat 3 ∣ z)) :
    ∀ m : Nat, (9 : Int) ∣ (intPow z (6 * m) - 1)
  | 0 => ⟨0, by simp [intPow]⟩
  | m + 1 => by
    have h1 : 6 * (m + 1) = 6 + 6 * m := by omega
    rw [h1, intPow_add]
    obtain ⟨q1, hq1⟩ := int_not_dvd3_pow6_mod9 hz
    obtain ⟨q2, hq2⟩ := int_not_dvd3_pow6m_mod9 hz m
    exact ⟨q1 * intPow z (6 * m) + q2, by grind⟩

theorem natPow_three_mod6 : ∀ u : Nat, 1 ≤ u → natPow 3 u % 6 = 3
  | 0, h => by omega
  | 1, _ => rfl
  | u + 2, _ => by
    have ih := natPow_three_mod6 (u + 1) (by omega)
    rw [natPow_succ 3 (u + 1)]
    have hm := Nat.mul_mod 3 (natPow 3 (u + 1)) 6
    rw [ih] at hm
    omega

/-- **Theorem 8 (Unconditional)**: Dyadic `n = 2^k` (`k ≥ 1, v_2(a) ≥ 1`) and ternary bi-power
    `n = 3^u + 3^v` (`u, v ≥ 1, v_3(a) = 0`) infinite families. -/
theorem thm8_dyadic_and_ternary_bipower :
    (∀ (r : Int) (s k : Nat),
      1 ≤ s → 1 ≤ k → (Int.ofNat 2 ∣ r) → ¬ (2 ∣ s) →
      IsIrreducibleQPoly (fermatKPoly r s (natPow 2 k))) ∧
    (∀ (r : Int) (s u v : Nat),
      1 ≤ s → 1 ≤ u → 1 ≤ v → ¬ (Int.ofNat 3 ∣ r) → ¬ (3 ∣ s) →
      IsIrreducibleQPoly (fermatKPoly r s (natPow 3 u + natPow 3 v))) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: n = 2^k (k >= 1), 2 ∣ r, 2 ∤ s -> Reverse Eisenstein at p = 2!
    intro r s k hs hk hr2 hs2
    let n := natPow 2 k
    obtain ⟨k0, hk0⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    have hn_ev : ∃ m : Nat, n = 2 * m := ⟨natPow 2 k0, by dsimp [n]; rw [hk0, natPow_succ]⟩
    have hn_ge2 : 2 ≤ n := by
      have := natPow_pos (by decide : 1 ≤ 2) k0
      dsimp [n]; rw [hk0, natPow_succ]; omega
    rw [fermatK_irreducible_iff_scaledL r hs n]
    have hdeg := scaledL_deg_even r s hn_ge2 hn_ev
    obtain ⟨m, hm⟩ := hn_ev
    have htop2 : polyCoeff (scaledLPoly r s n) n = 2 := by
      rw [scaledL_coeff_top r s (by omega), hm, intPow_neg_one_even m]; rfl
    have hfrob := frob_linear_prime_pow isNatPrime_two (Int.ofNat s) (-1) k
    apply irreducible_of_reverse_eisenstein isNatPrime_two (by omega : 1 ≤ n) hdeg
    · -- 2 ∤ L_0 = S^n + r^n
      rw [scaledL_coeff_zero r s (by omega)]
      rintro ⟨q, hq⟩
      obtain ⟨qr, hqr⟩ := hr2
      have hrn2 : Int.ofNat 2 ∣ intPow r n := by
        obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [hn', intPow_succ, hqr]
        exact ⟨qr * intPow r n', by grind⟩
      obtain ⟨qrn, hqrn⟩ := hrn2
      have hSn2 : Int.ofNat 2 ∣ intPow (Int.ofNat s) n := ⟨q - qrn, by grind⟩
      have hS2 := int_prime_dvd_pow isNatPrime_two n hSn2
      rw [int_dvd_iff_natAbs_dvd] at hS2
      exact hs2 hS2
    · -- 2 ∣ L_j for 1 <= j <= n
      intro j hj1 hj2
      by_cases heq : j = n
      · subst heq; rw [htop2]; exact ⟨1, by decide⟩
      · have hj_lt : j < n := by omega
        unfold scaledLPoly
        rw [polyCoeff_add, polyCoeff_add, polyCoeff_pow_X, polyCoeff_singleton]
        have hne1 : j ≠ n := by omega
        have hne0 : j ≠ 0 := by omega
        simp only [hne1, hne0, ↓reduceIte, Int.zero_add, Int.add_zero]
        unfold PolyModEq at hfrob
        have hfj := hfrob j
        rw [polyCoeff_add, polyCoeff_singleton, polyCoeff_scale, polyCoeff_pow_X] at hfj
        have hne1' : j ≠ natPow 2 k := hne1
        simp only [hne1', hne0, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.sub_zero] at hfj
        exact hfj
    · rw [htop2]; rintro ⟨q, hq⟩; change (2 : Int) = 4 * q at hq; omega
  · -- Part 2: n = 3^u + 3^v (u, v >= 1), 3 ∤ r, 3 ∤ s -> Standard Eisenstein on L(X - S) at p = 3!
    intro r s u v hs hu hv hr3 hs3
    let a := natPow 3 u
    let b := natPow 3 v
    let n := a + b
    let S := Int.ofNat s
    have ha_mod6 : a % 6 = 3 := natPow_three_mod6 u hu
    have hb_mod6 : b % 6 = 3 := natPow_three_mod6 v hv
    have hn_mod6 : n % 6 = 0 := by dsimp [n]; omega
    have hn_ge6 : 6 ≤ n := by dsimp [n]; omega
    obtain ⟨m6, hm6⟩ : ∃ m6, n = 6 * m6 := ⟨n / 6, by omega⟩
    have hn_ev : ∃ m2 : Nat, n = 2 * m2 := ⟨3 * m6, by omega⟩
    rw [fermatK_irreducible_iff_scaledL r hs n, ← irreducible_comp_shift_iff (-S)]
    let Q := polyComp (scaledLPoly r s n) [-S, 1]
    have hdegQ : polyDeg Q = n := by
      dsimp [Q]
      rw [polyDeg_comp_shift, scaledL_deg_even r s (by omega) hn_ev]
    -- Show Q(X) ≡ (-S + X)^n + (2S - X)^n + r^n (exact PolyEq)!
    have hQ_eq : PolyEq Q
        (polyAdd (polyAdd (polyPow [-S, 1] n) (polyPow [2 * S, -1] n)) [intPow r n]) := by
      dsimp [Q]
      unfold scaledLPoly
      apply PolyEq.trans (polyComp_add _ [intPow r n] [-S, 1])
      apply PolyEq.add_congr
      · apply PolyEq.trans (polyComp_add _ _ [-S, 1])
        apply PolyEq.add_congr
        · apply PolyEq.trans (polyComp_pow [0, 1] n [-S, 1])
          apply polyPow_congr
          intro idx
          cases idx with
          | zero => simp [polyComp, polyAdd, polyMul, polyScale]
          | succ j1 =>
            cases j1 with
            | zero => simp [polyComp, polyAdd, polyMul, polyScale]
            | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
        · apply PolyEq.trans (polyComp_pow [S, -1] n [-S, 1])
          apply polyPow_congr
          intro idx
          cases idx with
          | zero => simp [polyComp, polyAdd, polyMul, polyScale]; omega
          | succ j1 =>
            cases j1 with
            | zero => simp [polyComp, polyAdd, polyMul, polyScale]
            | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
      · intro idx
        change polyCoeff (polyAdd [intPow r n] (polyMul [-S, 1] [])) idx =
               polyCoeff [intPow r n] idx
        rw [polyCoeff_add, polyMul_nil_right [-S, 1] idx, polyCoeff_nil, Int.add_zero]
    -- Compute Q mod 3 using Frobenius!
    have hQ_mod3 : PolyModEq (Int.ofNat 3) Q
        (polyAdd [2 * (S * S) + intPow r n] (polyScale 2 (polyPow [0, 1] n))) := by
      apply PolyModEq.trans (PolyModEq.of_PolyEq _ hQ_eq)
      -- First term: [-S, 1]^(a + b) = [-S, 1]^a * [-S, 1]^b ≡ (-S + X^a)(-S + X^b) mod 3
      have hf1a := frob_linear_prime_pow isNatPrime_three (-S) 1 u
      have hf1b := frob_linear_prime_pow isNatPrime_three (-S) 1 v
      have ht1 : PolyModEq (Int.ofNat 3) (polyPow [-S, 1] n)
          (polyMul (polyAdd [-S] (polyScale 1 (polyPow [0, 1] a)))
                   (polyAdd [-S] (polyScale 1 (polyPow [0, 1] b)))) :=
        PolyModEq.trans (PolyModEq.of_PolyEq _ (polyPow_add [-S, 1] a b))
          (PolyModEq.mul hf1a hf1b)
      -- Second term: [2S, -1] ≡ [-S, -1] mod 3, and [-S, -1] = (-1) • [S, 1], even n -> [S, 1]^n!
      have h2S_cong : PolyModEq (Int.ofNat 3) [2 * S, -1] [-S, -1] := by
        intro idx
        cases idx with
        | zero => exact ⟨S, by change (2 * S - (-S)) = (3 : Int) * S; omega⟩
        | succ j1 => cases j1 <;> exact ⟨0, by simp⟩
      have hneg_even_pow : PolyEq (polyPow [-S, -1] n) (polyPow [S, 1] n) := by
        have hsc : PolyEq [-S, -1] (polyScale (-1) [S, 1]) := by
          intro idx
          cases idx with
          | zero => simp [polyScale]
          | succ j1 => cases j1 with | zero => simp [polyScale] | succ _ => rfl
        apply PolyEq.trans (polyPow_congr hsc n)
        apply PolyEq.trans (polyPow_scale (-1) [S, 1] n)
        obtain ⟨m2, hm2⟩ := hn_ev
        intro idx
        rw [polyCoeff_scale, hm2, intPow_neg_one_even m2, Int.one_mul]
      have hf2a := frob_linear_prime_pow isNatPrime_three S 1 u
      have hf2b := frob_linear_prime_pow isNatPrime_three S 1 v
      have ht2 : PolyModEq (Int.ofNat 3) (polyPow [2 * S, -1] n)
          (polyMul (polyAdd [S] (polyScale 1 (polyPow [0, 1] a)))
                   (polyAdd [S] (polyScale 1 (polyPow [0, 1] b)))) :=
        PolyModEq.trans (PolyModEq.pow h2S_cong n)
          (PolyModEq.trans (PolyModEq.of_PolyEq _ hneg_even_pow)
            (PolyModEq.trans (PolyModEq.of_PolyEq _ (polyPow_add [S, 1] a b))
              (PolyModEq.mul hf2a hf2b)))
      apply PolyModEq.trans (PolyModEq.add (PolyModEq.add ht1 ht2) (PolyModEq.refl _ [intPow r n]))
      apply PolyModEq.of_PolyEq
      -- Exact ring identity in ℤ[X]:
      -- (-S + X^a)(-S + X^b) + (S + X^a)(S + X^b) + r^n = (2 S^2 + r^n) + 2 X^(a + b)!
      let Xa := polyPow [0, 1] a
      let Xb := polyPow [0, 1] b
      have hsc1 : ∀ P : IntPoly, PolyEq (polyScale 1 P) P := by
        intro P idx; rw [polyCoeff_scale, Int.one_mul]
      have hexp1 : PolyEq
          (polyMul (polyAdd [-S] (polyScale 1 Xa)) (polyAdd [-S] (polyScale 1 Xb)))
          (polyAdd (polyAdd [S * S] (polyScale (-S) (polyAdd Xa Xb))) (polyMul Xa Xb)) := by
        apply PolyEq.trans (PolyEq.mul_left _ (PolyEq.add_congr (PolyEq.refl _) (hsc1 Xa)))
        apply PolyEq.trans (PolyEq.mul_right _ (PolyEq.add_congr (PolyEq.refl _) (hsc1 Xb)))
        apply PolyEq.trans (polyAdd_mul [-S] Xa (polyAdd [-S] Xb))
        apply PolyEq.trans (PolyEq.add_congr (PolyEq.refl _) (polyMul_add Xa [-S] Xb))
        intro idx
        have hc1 := polyMul_const_left (-S) (polyAdd [-S] Xb) idx
        have hc2 : polyCoeff (polyMul Xa [-S]) idx = (-S) * polyCoeff Xa idx := by
          rw [polyMul_comm Xa [-S] idx, polyMul_const_left (-S) Xa idx, polyCoeff_scale]
        simp only [polyCoeff_add] at hc1 ⊢
        rw [polyCoeff_scale, polyCoeff_add] at hc1
        rw [hc1, hc2, polyCoeff_scale, polyCoeff_add]
        cases idx <;> simp <;> grind
      have hexp2 : PolyEq
          (polyMul (polyAdd [S] (polyScale 1 Xa)) (polyAdd [S] (polyScale 1 Xb)))
          (polyAdd (polyAdd [S * S] (polyScale S (polyAdd Xa Xb))) (polyMul Xa Xb)) := by
        apply PolyEq.trans (PolyEq.mul_left _ (PolyEq.add_congr (PolyEq.refl _) (hsc1 Xa)))
        apply PolyEq.trans (PolyEq.mul_right _ (PolyEq.add_congr (PolyEq.refl _) (hsc1 Xb)))
        apply PolyEq.trans (polyAdd_mul [S] Xa (polyAdd [S] Xb))
        apply PolyEq.trans (PolyEq.add_congr (PolyEq.refl _) (polyMul_add Xa [S] Xb))
        intro idx
        have hc1 := polyMul_const_left S (polyAdd [S] Xb) idx
        have hc2 : polyCoeff (polyMul Xa [S]) idx = S * polyCoeff Xa idx := by
          rw [polyMul_comm Xa [S] idx, polyMul_const_left S Xa idx, polyCoeff_scale]
        simp only [polyCoeff_add] at hc1 ⊢
        rw [polyCoeff_scale, polyCoeff_add] at hc1
        rw [hc1, hc2, polyCoeff_scale, polyCoeff_add]
        cases idx <;> simp <;> grind
      apply PolyEq.trans (PolyEq.add_congr (PolyEq.add_congr hexp1 hexp2) (PolyEq.refl _))
      have hXab : PolyEq (polyMul Xa Xb) (polyPow [0, 1] n) :=
        PolyEq.symm (polyPow_add [0, 1] a b)
      intro idx
      simp only [polyCoeff_add, polyCoeff_scale, hXab idx, polyCoeff_singleton]
      by_cases h0 : idx = 0
      · subst h0; simp; grind
      · simp [h0]; grind
    have hS_nd3 : ¬ (Int.ofNat 3 ∣ S) := by
      rw [int_dvd_iff_natAbs_dvd]; exact hs3
    have hconst_mod3 : Int.ofNat 3 ∣ (2 * (S * S) + intPow r n) := by
      have hsq_mod3 : ∀ z : Int, ¬ (Int.ofNat 3 ∣ z) → (3 : Int) ∣ (z * z - 1) := by
        intro z hz
        let qz := z / 3
        let rz := z % 3
        have hdiv : z = 3 * qz + rz := by dsimp [qz, rz]; omega
        have hbnd : 0 ≤ rz ∧ rz < 3 := by dsimp [rz]; omega
        have hnz : rz ≠ 0 := fun h0 => hz (by rw [hdiv, h0, Int.add_zero]; exact ⟨qz, rfl⟩)
        have hrc : rz = 1 ∨ rz = 2 := by omega
        rw [hdiv]
        rcases hrc with h1 | h2
        · rw [h1]; exact ⟨3 * (qz * qz) + 2 * qz, by grind⟩
        · rw [h2]; exact ⟨3 * (qz * qz) + 4 * qz + 1, by grind⟩
      obtain ⟨q1, hq1⟩ := hsq_mod3 S hS_nd3
      obtain ⟨q2, hq2⟩ := int_not_dvd3_pow6m_mod9 hr3 m6
      rw [hm6]
      exact ⟨2 * q1 + 3 * q2 + 1, by change 2 * (S * S) + intPow r (6 * m6) = 3 * _; grind⟩
    apply irreducible_of_standard_eisenstein isNatPrime_three (by omega : 1 ≤ n) hdegQ
    · -- 3 ∤ polyCoeff Q n
      have htop_cong := hQ_mod3 n
      rw [polyCoeff_add, polyCoeff_singleton, polyCoeff_scale, polyCoeff_pow_X] at htop_cong
      have hne0 : n ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, Int.zero_add, Int.mul_one] at htop_cong
      obtain ⟨qt, hqt⟩ := htop_cong
      rintro ⟨qd, hqd⟩
      change polyCoeff Q n - 2 = 3 * qt at hqt
      change polyCoeff Q n = 3 * qd at hqd
      omega
    · -- 3 ∣ polyCoeff Q k for k < n
      intro k hk_lt
      have hkc := hQ_mod3 k
      rw [polyCoeff_add, polyCoeff_singleton, polyCoeff_scale, polyCoeff_pow_X] at hkc
      have hne : k ≠ n := by omega
      simp only [hne, ↓reduceIte, Int.mul_zero, Int.add_zero] at hkc
      obtain ⟨qk, hqk⟩ := hkc
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte] at hqk
        obtain ⟨qc, hqc⟩ := hconst_mod3
        exact ⟨qk + qc, by grind⟩
      · simp only [hk0, ↓reduceIte, Int.sub_zero] at hqk
        exact ⟨qk, hqk⟩
    · -- 9 ∤ polyCoeff Q 0 = (-S)^n + (2S)^n + r^n = (2^n + 1) S^n + r^n ≡ 3 (mod 9)!
      have hQ0 : polyCoeff Q 0 = (intPow 2 n + 1) * intPow S n + intPow r n := by
        rw [hQ_eq 0, polyCoeff_add, polyCoeff_add,
            polyCoeff_pow_linear, polyCoeff_pow_linear, polyCoeff_singleton]
        simp only [natBinom_zero_right, Nat.sub_zero, intPow_zero, ↓reduceIte]
        obtain ⟨m2, hm2⟩ := hn_ev
        have hnegS : intPow (-S) n = intPow S n := by
          rw [intPow_neg S n, hm2, intPow_neg_one_even m2, Int.one_mul]
        rw [hnegS, intPow_mul 2 S n]
        change (1 : Int) * intPow S n * 1 + (1 : Int) * (intPow 2 n * intPow S n) * 1 +
               intPow r n = (intPow 2 n + 1) * intPow S n + intPow r n
        grind
      rw [hQ0, hm6]
      have h2_nd3 : ¬ (Int.ofNat 3 ∣ (2 : Int)) := by
        rintro ⟨q, hq⟩; change (2 : Int) = 3 * q at hq; omega
      obtain ⟨q2, hq2⟩ := int_not_dvd3_pow6m_mod9 h2_nd3 m6
      obtain ⟨qS, hqS⟩ := int_not_dvd3_pow6m_mod9 hS_nd3 m6
      obtain ⟨qr, hqr⟩ := int_not_dvd3_pow6m_mod9 hr3 m6
      rintro ⟨q9, hq9⟩
      change ((intPow 2 (6 * m6) + 1) * intPow S (6 * m6) + intPow r (6 * m6)) = 9 * q9 at hq9
      have hmod9 : ((intPow 2 (6 * m6) + 1) * intPow S (6 * m6) + intPow r (6 * m6)) =
          9 * (q2 * (9 * qS + 1) + 2 * qS + qr) + 3 := by grind
      omega

/-! ### Proof of Theorem 9: Global Capelli Equivalence & Conditional Resolution -/

def HigherCenteredCapelliSpec : Prop :=
  ∀ (r : Int) (s n : Nat),
    1 ≤ s → 5 ≤ n → r ≠ 0 → r ≠ Int.ofNat s → r + Int.ofNat s ≠ 0 →
    IsIrreducibleQPoly (halfCenteredPoly r s n) ∧
    ¬ HasConjugateSplit (evenCenteredPoly r s n)

/-- **Theorem 9 (Unconditional Capelli Equivalence + Conditional Global Resolution)**. -/
theorem thm9_global_capelli_and_conditional :
    (∀ (r : Int) (s n : Nat), 1 ≤ s → 2 ≤ n →
      (IsIrreducibleQPoly (fermatKPoly r s n) ↔
       (IsIrreducibleQPoly (halfCenteredPoly r s n) ∧
        ¬ HasConjugateSplit (evenCenteredPoly r s n)))) ∧
    (HigherCenteredCapelliSpec →
      ∀ (r : Int) (s n : Nat),
        1 ≤ s → 2 ≤ n → r ≠ 0 → r ≠ Int.ofNat s → r + Int.ofNat s ≠ 0 →
        IsIrreducibleQPoly (fermatKPoly r s n)) := by
  refine ⟨fun r s n hs _ => fermatK_irreducible_iff_capelli r hs, ?_⟩
  intro hspec r s n hs hn hr0 hr_pos1 hr_neg1
  by_cases hn2 : n = 2
  · subst hn2; exact thm2_irreducible_deg_two r hs
  · by_cases hn3 : n = 3
    · subst hn3; exact thm3_irreducible_deg_three hs hr0 hr_neg1
    · by_cases hn4 : n = 4
      · subst hn4; exact thm4_irreducible_deg_four hs hr_pos1 hr_neg1
      · exact (fermatK_irreducible_iff_capelli r hs).mpr
          (hspec r s n hs (by omega) hr0 hr_pos1 hr_neg1)

end FermatPoly
