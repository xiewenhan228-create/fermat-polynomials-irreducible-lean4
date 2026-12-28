module

public import FermatPoly.Poly

@[expose] public section

/-!
# Gauss's Lemma, Dumas Newton Polygon, Affine Invariance & Capelli Equivalence
(`FermatPoly/GaussDumas.lean`)

Establishes in pure core Lean 4 (`Init` only):
1. Prime divisibility, exact `p`-adic valuation `intVp`, and Gauss's primitive factorization lemma;
2. Reverse Eisenstein, Standard Eisenstein, and **Dumas's Single-Segment Newton Polygon Theorem**;
3. Bidirectional `ℚ`-irreducibility invariance under linear substitutions `X ↦ α X + β` (`α ≠ 0`);
4. Pseudo-Euclidean polynomial Bézout GCD and **Capelli's Even-Polynomial Equivalence**
   (`W(u²)` is `ℚ`-irreducible iff `W(w)` is `ℚ`-irreducible and `W(u²)` has no conjugate split).
-/

namespace FermatPoly

/-! ### Elementary Arithmetic & Prime Valuation Helpers -/

theorem int_ofNat_ne_zero {n : Nat} (hn : 1 ≤ n) : Int.ofNat n ≠ 0 := by
  simp only [Int.ofNat_eq_natCast]
  omega

theorem int_sgn_mul_eq_natAbs (b : Int) :
    (if 0 ≤ b then (1 : Int) else -1) * b = Int.ofNat b.natAbs := by
  cases b with
  | ofNat n =>
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
    simp only [h0, ↓reduceIte, Int.one_mul]
    rfl
  | negSucc n =>
    have hnot : ¬ ((0 : Int) ≤ Int.negSucc n) := by omega
    simp only [hnot, ↓reduceIte]
    change (-1 : Int) * (- Int.ofNat (n + 1)) = Int.ofNat (n + 1)
    simp only [Int.ofNat_eq_natCast]
    omega

def IsNatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsNatPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp_eq
  · exact h1
  · exfalso
    exact hnd (hp_eq ▸ Nat.gcd_dvd_right p a)

theorem prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left (prime_coprime_of_not_dvd hp ha) hd)

theorem int_dvd_iff_natAbs_dvd (p : Nat) (z : Int) :
    (Int.ofNat p ∣ z) ↔ (p ∣ z.natAbs) := by
  constructor
  · rintro ⟨q, hq⟩
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_mul] at habs
    exact ⟨q.natAbs, habs⟩
  · rintro ⟨k, hk⟩
    cases z with
    | ofNat n =>
      change n = p * k at hk
      refine ⟨Int.ofNat k, ?_⟩
      have h1 : Int.ofNat (p * k) = Int.ofNat p * Int.ofNat k := rfl
      rw [← h1, ← hk]
    | negSucc n =>
      change n + 1 = p * k at hk
      refine ⟨- Int.ofNat k, ?_⟩
      have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
      have h1 : Int.ofNat (p * k) = Int.ofNat p * Int.ofNat k := rfl
      rw [hneg, hk, h1, Int.mul_neg]

theorem int_prime_dvd_mul {p : Nat} {a b : Int} (hp : IsNatPrime p)
    (hd : Int.ofNat p ∣ a * b) : (Int.ofNat p ∣ a) ∨ (Int.ofNat p ∣ b) := by
  rw [int_dvd_iff_natAbs_dvd p (a * b), Int.natAbs_mul] at hd
  rw [int_dvd_iff_natAbs_dvd p a, int_dvd_iff_natAbs_dvd p b]
  exact prime_dvd_mul hp hd

theorem int_prime_dvd_pow {p : Nat} {a : Int} (hp : IsNatPrime p) :
    ∀ n : Nat, (Int.ofNat p ∣ intPow a n) → (Int.ofNat p ∣ a)
  | 0 => fun hd => by
    exfalso
    rw [int_dvd_iff_natAbs_dvd] at hd
    have h1 : (intPow a 0).natAbs = 1 := rfl
    rw [h1] at hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.1
    omega
  | n + 1 => fun hd => by
    rw [intPow_succ] at hd
    rcases int_prime_dvd_mul hp hd with h1 | h2
    · exact h1
    · exact int_prime_dvd_pow hp n h2

theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsNatPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn2
    by_cases hcomp : ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n
    · obtain ⟨d, hd2, hdlt, hdn⟩ := hcomp
      obtain ⟨p, hp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩
    · refine ⟨n, ⟨hn2, ?_⟩, Nat.dvd_refl n⟩
      intro d hdn
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        obtain ⟨u, hu⟩ := hdn
        rw [Nat.zero_mul] at hu
        omega
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hn_eq : d = n
        · exact Or.inr hn_eq
        · exfalso
          exact hcomp ⟨d, by omega, by omega, hdn⟩

theorem natPow_pos {b : Nat} (hb : 1 ≤ b) : ∀ n : Nat, 1 ≤ natPow b n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [natPow_succ]
    exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hb (natPow_pos hb n))

theorem natPow_add (b : Nat) : ∀ m n : Nat, natPow b (m + n) = natPow b m * natPow b n
  | 0, _ => by simp [natPow]
  | m + 1, n => by
    rw [Nat.succ_add, natPow_succ, natPow_succ, natPow_add b m n, Nat.mul_assoc]

/-- Exact `p`-adic valuation `natVp p n` for `n >= 1` (`0` when `n = 0` or `p < 2`). -/
theorem extract_nat_prime_pow {p : Nat} (hp : IsNatPrime p) :
    ∀ n : Nat, 1 ≤ n → ∃ (v q : Nat), 1 ≤ q ∧ ¬ (p ∣ q) ∧ n = natPow p v * q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hd : p ∣ n
    · obtain ⟨m, hm⟩ := hd
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, Nat.mul_zero] at hm; omega
      have hlt : m < n := by
        have := hp.1
        have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      obtain ⟨v, q, hq1, hq_nd, hmq⟩ := ih m hlt hm1
      refine ⟨v + 1, q, hq1, hq_nd, ?_⟩
      rw [hm, hmq, natPow_succ, Nat.mul_assoc]
    · exact ⟨0, n, hn1, hd, by simp [natPow]⟩

/-! ### `ℚ`-Irreducibility, Rational Roots, Conjugate Splitting & Gauss's Lemma -/

def IsIrreducibleQPoly (P : IntPoly) : Prop :=
  1 ≤ polyDeg P ∧
  ∀ (m : Nat) (A B : IntPoly),
    1 ≤ m → 1 ≤ polyDeg A → 1 ≤ polyDeg B →
    PolyEq (polyScale (Int.ofNat m) P) (polyMul A B) → False

def HasRationalRoot (P : IntPoly) : Prop :=
  ∃ (u : Int) (v m : Nat) (Q : IntPoly),
    1 ≤ v ∧ 1 ≤ m ∧ PolyEq (polyScale (Int.ofNat m) P) (polyMul [-u, Int.ofNat v] Q)

def HasConjugateSplit (F : IntPoly) : Prop :=
  ∃ (m1 : Nat) (m2 : Int) (G : IntPoly),
    1 ≤ m1 ∧ m2 ≠ 0 ∧ 1 ≤ polyDeg G ∧
    PolyEq (polyScale (Int.ofNat m1) F) (polyScale m2 (polyMul G (polyNegVar G)))

theorem irreducible_polyEq_iff {P Q : IntPoly} (h : PolyEq P Q) :
    IsIrreducibleQPoly P ↔ IsIrreducibleQPoly Q := by
  unfold IsIrreducibleQPoly
  rw [polyDeg_eq_of_PolyEq h]
  constructor
  · rintro ⟨hd, hno⟩
    refine ⟨hd, fun m A B hm hdA hdB heq => hno m A B hm hdA hdB ?_⟩
    exact PolyEq.trans (PolyEq.scale_congr (Int.ofNat m) h) heq
  · rintro ⟨hd, hno⟩
    refine ⟨hd, fun m A B hm hdA hdB heq => hno m A B hm hdA hdB ?_⟩
    exact PolyEq.trans (PolyEq.scale_congr (Int.ofNat m) (PolyEq.symm h)) heq

theorem irreducible_scale_iff {c : Int} (hc : c ≠ 0) (P : IntPoly) :
    IsIrreducibleQPoly (polyScale c P) ↔ IsIrreducibleQPoly P := by
  by_cases hnil : polyTrim P = []
  · have h0 : PolyEq (polyScale c P) [] := by
      intro k; rw [polyCoeff_scale, (polyTrim_eq_nil_iff P).mp hnil k, Int.mul_zero]; rfl
    have hP0 : PolyEq P [] := fun k => (polyTrim_eq_nil_iff P).mp hnil k
    rw [irreducible_polyEq_iff h0, irreducible_polyEq_iff hP0]
  · obtain ⟨_, hdeg_sc, _⟩ := polyDeg_scale_nonzero hc hnil
    unfold IsIrreducibleQPoly
    rw [hdeg_sc]
    constructor
    · rintro ⟨hd, hno⟩
      refine ⟨hd, fun m A B hm hdA hdB heq => ?_⟩
      let sgn : Int := if 0 ≤ c then 1 else -1
      have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split <;> decide
      have hA_ne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
      have hd_sA : polyDeg (polyScale (sgn * c) A) = polyDeg A :=
        (polyDeg_scale_nonzero (Int.mul_ne_zero hsgn_ne hc) hA_ne).2.1
      -- Wait: even simpler! (m * c.natAbs) * (c * P) = ((sgn * m_sign? No: m * (c * P) = c * (m * P) = c * (A * B) = (c * A) * B)!)
      have hd_cA : polyDeg (polyScale c A) = polyDeg A :=
        (polyDeg_scale_nonzero hc hA_ne).2.1
      apply hno m (polyScale c A) B hm (by omega) hdB
      intro k
      rw [polyScale_mul c A B k, polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, ← heq k, polyCoeff_scale]
      grind
    · rintro ⟨hd, hno⟩
      refine ⟨hd, fun m A B hm hdA hdB heq => ?_⟩
      let sgn : Int := if 0 ≤ c then 1 else -1
      have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split <;> decide
      have habs_pos : 1 ≤ c.natAbs := by
        have := Int.natAbs_ne_zero.mpr hc; omega
      have hsgn_c : sgn * c = Int.ofNat c.natAbs := int_sgn_mul_eq_natAbs c
      have hA_ne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
      have hd_sA : polyDeg (polyScale sgn A) = polyDeg A :=
        (polyDeg_scale_nonzero hsgn_ne hA_ne).2.1
      apply hno (m * c.natAbs) (polyScale sgn A) B (Nat.mul_le_mul hm habs_pos) (by omega) hdB
      intro k
      rw [polyScale_mul sgn A B k, polyCoeff_scale, polyCoeff_scale]
      have hk := heq k
      rw [polyCoeff_scale, polyCoeff_scale] at hk
      rw [← hk]
      have h1 : sgn * (Int.ofNat m * (c * polyCoeff P k)) =
          (Int.ofNat m * (sgn * c)) * polyCoeff P k := by grind
      rw [h1, hsgn_c]
      simp only [Int.ofNat_eq_natCast]; push_cast; grind

theorem exists_min_nondiv_coeff {p : Nat} {A : IntPoly}
    (hex : ∃ k : Nat, ¬ (Int.ofNat p ∣ polyCoeff A k)) :
    ∃ i0 : Nat, ¬ (Int.ofNat p ∣ polyCoeff A i0) ∧
      ∀ i : Nat, i < i0 → (Int.ofNat p ∣ polyCoeff A i) := by
  obtain ⟨k, hk⟩ := hex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hprev : ∃ j : Nat, j < k ∧ ¬ (Int.ofNat p ∣ polyCoeff A j)
    · obtain ⟨j, hjlt, hj⟩ := hprev
      exact ih j hjlt hj
    · refine ⟨k, hk, ?_⟩
      intro i hilt
      by_contra hnd
      exact hprev ⟨i, hilt, hnd⟩

theorem prime_dvd_mul_poly_iff {p : Nat} (hp : IsNatPrime p) (A B : IntPoly) :
    (∀ k : Nat, Int.ofNat p ∣ polyCoeff (polyMul A B) k) ↔
    (∀ k : Nat, Int.ofNat p ∣ polyCoeff A k) ∨ (∀ k : Nat, Int.ofNat p ∣ polyCoeff B k) := by
  constructor
  · intro hprod
    by_cases hA : ∀ k : Nat, Int.ofNat p ∣ polyCoeff A k
    · exact Or.inl hA
    · right
      by_contra hB
      have hexA : ∃ k, ¬ (Int.ofNat p ∣ polyCoeff A k) := by
        by_contra hall; apply hA; intro k; by_contra hk; exact hall ⟨k, hk⟩
      have hexB : ∃ k, ¬ (Int.ofNat p ∣ polyCoeff B k) := by
        by_contra hall; apply hB; intro k; by_contra hk; exact hall ⟨k, hk⟩
      obtain ⟨i0, hi0_nd, hi0_min⟩ := exists_min_nondiv_coeff hexA
      obtain ⟨j0, hj0_nd, hj0_min⟩ := exists_min_nondiv_coeff hexB
      have hsum_dvd := hprod (i0 + j0)
      rw [polyCoeff_mul] at hsum_dvd
      let term (i : Nat) : Int := polyCoeff A i * polyCoeff B (i0 + j0 - i)
      let rest (i : Nat) : Int := if i == i0 then 0 else term i
      have hdecomp : finSumInt (i0 + j0 + 1) term =
          finSumInt (i0 + j0 + 1) rest + polyCoeff A i0 * polyCoeff B j0 := by
        have hsingle : polyCoeff A i0 * polyCoeff B j0 =
            finSumInt (i0 + j0 + 1) (fun i => if i == i0 then term i else 0) := by
          symm
          rw [finSumInt_eq_single i0 (by omega)]
          · simp [term]
          · intro i _ hne
            have hf : (i == i0) = false := by
              cases h : (i == i0)
              · rfl
              · exact False.elim (hne (eq_of_beq h))
            rw [hf]; rfl
        rw [hsingle, ← finSumInt_add]
        apply finSumInt_congr
        intro i _; dsimp only [rest]; cases (i == i0) <;> simp
      change Int.ofNat p ∣ finSumInt (i0 + j0 + 1) term at hsum_dvd
      rw [hdecomp] at hsum_dvd
      have hrest_dvd : Int.ofNat p ∣ finSumInt (i0 + j0 + 1) rest := by
        apply finSumInt_dvd
        intro i _
        dsimp only [rest, term]
        by_cases heq : i = i0
        · subst heq; simp
        · have hf : (i == i0) = false := by
            cases h : (i == i0)
            · rfl
            · exact False.elim (heq (eq_of_beq h))
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < i0
          · obtain ⟨u, hu⟩ := hi0_min i hlt
            exact ⟨u * polyCoeff B (i0 + j0 - i), by rw [hu]; grind⟩
          · have hjlt : i0 + j0 - i < j0 := by omega
            obtain ⟨v, hv⟩ := hj0_min (i0 + j0 - i) hjlt
            exact ⟨polyCoeff A i * v, by rw [hv]; grind⟩
      obtain ⟨u1, hu1⟩ := hsum_dvd
      obtain ⟨u2, hu2⟩ := hrest_dvd
      have hmid : Int.ofNat p ∣ polyCoeff A i0 * polyCoeff B j0 := ⟨u1 - u2, by grind⟩
      rcases int_prime_dvd_mul hp hmid with h1 | h2
      · exact hi0_nd h1
      · exact hj0_nd h2
  · intro h k
    rw [polyCoeff_mul]
    apply finSumInt_dvd
    intro i _
    rcases h with hA | hB
    · obtain ⟨u, hu⟩ := hA i; exact ⟨u * polyCoeff B (k - i), by rw [hu]; grind⟩
    · obtain ⟨v, hv⟩ := hB (k - i); exact ⟨polyCoeff A i * v, by rw [hv]; grind⟩

def polyDivInt (p : Nat) : IntPoly → IntPoly
  | [] => []
  | c :: cs => (c / Int.ofNat p) :: polyDivInt p cs

theorem polyScale_divInt {p : Nat} (P : IntPoly)
    (hdvd : ∀ k : Nat, Int.ofNat p ∣ polyCoeff P k) :
    polyScale (Int.ofNat p) (polyDivInt p P) = P := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyDivInt, polyScale]
    congr 1
    · obtain ⟨q, hq⟩ := hdvd 0
      simp only [polyCoeff_cons_zero] at hq
      by_cases hp0 : p = 0
      · subst hp0; simp at hq; simp [hq]
      · rw [hq, Int.mul_ediv_cancel_left q (int_ofNat_ne_zero (by omega))]
    · exact ih (fun k => hdvd (k + 1))

theorem gauss_int_factorization {P A B : IntPoly} {m : Nat}
    (hm : 1 ≤ m) (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ [])
    (heq : PolyEq (polyScale (Int.ofNat m) P) (polyMul A B)) :
    ∃ A' B' : IntPoly,
      polyTrim A' ≠ [] ∧ polyTrim B' ≠ [] ∧
      polyDeg A' = polyDeg A ∧ polyDeg B' = polyDeg B ∧
      PolyEq P (polyMul A' B') := by
  induction m using Nat.strongRecOn generalizing A B with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨A, B, hA, hB, rfl, rfl, ?_⟩
      intro k
      have hk := heq k
      simp only [polyCoeff_scale, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul] at hk
      exact hk
    · obtain ⟨p, hp, hpm⟩ := exists_prime_factor m (by omega)
      obtain ⟨m', hm_eq⟩ := hpm
      have hm'_pos : 1 ≤ m' := by
        by_contra h0; have hm0 : m' = 0 := by omega
        rw [hm0, Nat.mul_zero] at hm_eq; omega
      have hm'_lt : m' < m := by
        have := hp.1
        have : 1 * m' < p * m' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hall_p : ∀ k : Nat, Int.ofNat p ∣ polyCoeff (polyMul A B) k := by
        intro k
        rw [← heq k, polyCoeff_scale, hm_eq]
        refine ⟨Int.ofNat m' * polyCoeff P k, ?_⟩
        push_cast; grind
      rcases (prime_dvd_mul_poly_iff hp A B).mp hall_p with hA_p | hB_p
      · let A1 := polyDivInt p A
        have hA_eq : polyScale (Int.ofNat p) A1 = A := polyScale_divInt A hA_p
        have hA1_ne : polyTrim A1 ≠ [] := by
          intro hnil; apply hA; rw [← hA_eq]; apply (polyTrim_eq_nil_iff _).mpr
          intro k; rw [polyCoeff_scale, (polyTrim_eq_nil_iff A1).mp hnil k, Int.mul_zero]
        have hA1_deg : polyDeg A1 = polyDeg A := by
          rw [← hA_eq]
          exact (polyDeg_scale_nonzero (int_ofNat_ne_zero (by have := hp.1; omega)) hA1_ne).2.1.symm
        have heq' : PolyEq (polyScale (Int.ofNat m') P) (polyMul A1 B) := by
          intro k
          have hk := heq k
          rw [← hA_eq, polyScale_mul (Int.ofNat p) A1 B k, polyCoeff_scale, polyCoeff_scale, hm_eq] at hk
          have hcast : Int.ofNat (p * m') * polyCoeff P k =
              Int.ofNat p * (Int.ofNat m' * polyCoeff P k) := by
            simp only [Int.ofNat_eq_natCast]; push_cast; grind
          rw [hcast] at hk
          rw [polyCoeff_scale]
          exact Int.eq_of_mul_eq_mul_left (int_ofNat_ne_zero (by have := hp.1; omega)) hk
        obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ :=
          ih m' hm'_lt hm'_pos hA1_ne hB heq'
        exact ⟨A', B', hA'ne, hB'ne, hdA'.trans hA1_deg, hdB', hP⟩
      · let B1 := polyDivInt p B
        have hB_eq : polyScale (Int.ofNat p) B1 = B := polyScale_divInt B hB_p
        have hB1_ne : polyTrim B1 ≠ [] := by
          intro hnil; apply hB; rw [← hB_eq]; apply (polyTrim_eq_nil_iff _).mpr
          intro k; rw [polyCoeff_scale, (polyTrim_eq_nil_iff B1).mp hnil k, Int.mul_zero]
        have hB1_deg : polyDeg B1 = polyDeg B := by
          rw [← hB_eq]
          exact (polyDeg_scale_nonzero (int_ofNat_ne_zero (by have := hp.1; omega)) hB1_ne).2.1.symm
        have heq' : PolyEq (polyScale (Int.ofNat m') P) (polyMul A B1) := by
          intro k
          have hk := heq k
          rw [← hB_eq, polyMul_scale A (Int.ofNat p) B1 k, polyCoeff_scale, polyCoeff_scale, hm_eq] at hk
          have hcast : Int.ofNat (p * m') * polyCoeff P k =
              Int.ofNat p * (Int.ofNat m' * polyCoeff P k) := by
            simp only [Int.ofNat_eq_natCast]; push_cast; grind
          rw [hcast] at hk
          rw [polyCoeff_scale]
          exact Int.eq_of_mul_eq_mul_left (int_ofNat_ne_zero (by have := hp.1; omega)) hk
        obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ :=
          ih m' hm'_lt hm'_pos hA hB1_ne heq'
        exact ⟨A', B', hA'ne, hB'ne, hdA', hdB'.trans hB1_deg, hP⟩

/-! ### Reverse Eisenstein, Standard Eisenstein & Dumas Single-Segment Newton Polygon -/

theorem exists_max_nondiv_coeff {p : Nat} {A : IntPoly} (d : Nat)
    (h0 : ¬ (Int.ofNat p ∣ polyCoeff A 0)) :
    ∃ imax : Nat, imax ≤ d ∧ ¬ (Int.ofNat p ∣ polyCoeff A imax) ∧
      ∀ i : Nat, imax < i → i ≤ d → (Int.ofNat p ∣ polyCoeff A i) := by
  induction d with
  | zero =>
    refine ⟨0, Nat.le_refl 0, h0, ?_⟩
    intro i hi1 hi2; omega
  | succ d' ih =>
    by_cases htop : Int.ofNat p ∣ polyCoeff A (d' + 1)
    · obtain ⟨im, him_le, him_nd, him_max⟩ := ih
      refine ⟨im, by omega, him_nd, ?_⟩
      intro i hi1 hi2
      by_cases heq : i = d' + 1
      · subst heq; exact htop
      · exact him_max i hi1 (by omega)
    · refine ⟨d' + 1, Nat.le_refl _, htop, ?_⟩
      intro i hi1 hi2; omega

theorem irreducible_of_reverse_eisenstein {P : IntPoly} {p d : Nat}
    (hp : IsNatPrime p) (hd1 : 1 ≤ d) (hdeg : polyDeg P = d)
    (h0 : ¬ (Int.ofNat p ∣ polyCoeff P 0))
    (hmid : ∀ k : Nat, 1 ≤ k → k ≤ d → Int.ofNat p ∣ polyCoeff P k)
    (htop : ¬ (Int.ofNat (p * p) ∣ polyCoeff P d)) :
    IsIrreducibleQPoly P := by
  refine ⟨by omega, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
  have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
  obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ := gauss_int_factorization hm hAne hBne heq
  have hd_sum : polyDeg A' + polyDeg B' = d := by
    have hm_deg := (polyDeg_mul hA'ne hB'ne).2.1
    rw [← polyDeg_eq_of_PolyEq hP, hdeg] at hm_deg
    exact hm_deg.symm
  have hP0 := hP 0
  rw [polyCoeff_mul] at hP0
  simp only [finSumInt, Nat.sub_zero, Int.zero_add] at hP0
  have hA'0 : ¬ (Int.ofNat p ∣ polyCoeff A' 0) := by
    rintro ⟨u, hu⟩; apply h0; rw [hP0, hu]; exact ⟨u * polyCoeff B' 0, by grind⟩
  have hB'0 : ¬ (Int.ofNat p ∣ polyCoeff B' 0) := by
    rintro ⟨v, hv⟩; apply h0; rw [hP0, hv]; exact ⟨polyCoeff A' 0 * v, by grind⟩
  obtain ⟨iM, hiM_le, hiM_nd, hiM_max⟩ := exists_max_nondiv_coeff (polyDeg A') hA'0
  obtain ⟨jM, hjM_le, hjM_nd, hjM_max⟩ := exists_max_nondiv_coeff (polyDeg B') hB'0
  have hij_zero : iM + jM = 0 := by
    by_contra hpos
    have hle_d : iM + jM ≤ d := by omega
    have hdvd_P := hmid (iM + jM) (by omega) hle_d
    rw [hP (iM + jM), polyCoeff_mul] at hdvd_P
    let term (i : Nat) : Int := polyCoeff A' i * polyCoeff B' (iM + jM - i)
    let rest (i : Nat) : Int := if i == iM then 0 else term i
    have hdecomp : finSumInt (iM + jM + 1) term =
        finSumInt (iM + jM + 1) rest + polyCoeff A' iM * polyCoeff B' jM := by
      have hsingle : polyCoeff A' iM * polyCoeff B' jM =
          finSumInt (iM + jM + 1) (fun i => if i == iM then term i else 0) := by
        symm
        rw [finSumInt_eq_single iM (by omega)]
        · simp [term]
        · intro i _ hne
          have hf : (i == iM) = false := by
            cases h : (i == iM)
            · rfl
            · exact False.elim (hne (eq_of_beq h))
          rw [hf]; rfl
      rw [hsingle, ← finSumInt_add]
      apply finSumInt_congr
      intro i _; dsimp only [rest]; cases (i == iM) <;> simp
    change Int.ofNat p ∣ finSumInt (iM + jM + 1) term at hdvd_P
    rw [hdecomp] at hdvd_P
    have hrest : Int.ofNat p ∣ finSumInt (iM + jM + 1) rest := by
      apply finSumInt_dvd
      intro i _
      dsimp only [rest, term]
      by_cases heq_i : i = iM
      · subst heq_i; simp
      · have hf : (i == iM) = false := by
          cases h : (i == iM)
          · rfl
          · exact False.elim (heq_i (eq_of_beq h))
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hgtA : iM < i
        · by_cases hleA : i ≤ polyDeg A'
          · obtain ⟨u, hu⟩ := hiM_max i hgtA hleA
            exact ⟨u * polyCoeff B' (iM + jM - i), by rw [hu]; grind⟩
          · rw [polyCoeff_gt_deg A' i (by omega), Int.zero_mul]; exact ⟨0, by simp⟩
        · have hgtB : jM < iM + jM - i := by omega
          by_cases hleB : iM + jM - i ≤ polyDeg B'
          · obtain ⟨v, hv⟩ := hjM_max (iM + jM - i) hgtB hleB
            exact ⟨polyCoeff A' i * v, by rw [hv]; grind⟩
          · rw [polyCoeff_gt_deg B' (iM + jM - i) (by omega), Int.mul_zero]; exact ⟨0, by simp⟩
    obtain ⟨u1, hu1⟩ := hdvd_P
    obtain ⟨u2, hu2⟩ := hrest
    have hmid_p : Int.ofNat p ∣ polyCoeff A' iM * polyCoeff B' jM := ⟨u1 - u2, by grind⟩
    rcases int_prime_dvd_mul hp hmid_p with h1 | h2
    · exact hiM_nd h1
    · exact hjM_nd h2
  have hi0 : iM = 0 := by omega
  have hj0 : jM = 0 := by omega
  subst hi0; subst hj0
  obtain ⟨uA, huA⟩ := hiM_max (polyDeg A') (by omega) (Nat.le_refl _)
  obtain ⟨uB, huB⟩ := hjM_max (polyDeg B') (by omega) (Nat.le_refl _)
  have hleadP : polyCoeff P d = polyCoeff A' (polyDeg A') * polyCoeff B' (polyDeg B') := by
    have hneP : polyTrim P ≠ [] := by intro h; simp [polyDeg, h] at hdeg; omega
    rw [← hdeg, polyCoeff_deg_eq_lead P hneP, polyLead_eq_of_PolyEq hP,
        (polyDeg_mul hA'ne hB'ne).2.2,
        polyCoeff_deg_eq_lead A' hA'ne, polyCoeff_deg_eq_lead B' hB'ne]
  apply htop
  rw [hleadP, huA, huB]
  refine ⟨uA * uB, ?_⟩
  push_cast; grind

theorem irreducible_of_standard_eisenstein {P : IntPoly} {p d : Nat}
    (hp : IsNatPrime p) (hd1 : 1 ≤ d) (hdeg : polyDeg P = d)
    (htop : ¬ (Int.ofNat p ∣ polyCoeff P d))
    (hlow : ∀ k : Nat, k < d → Int.ofNat p ∣ polyCoeff P k)
    (h0 : ¬ (Int.ofNat (p * p) ∣ polyCoeff P 0)) :
    IsIrreducibleQPoly P := by
  refine ⟨by omega, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
  have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
  obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ := gauss_int_factorization hm hAne hBne heq
  have hd_sum : polyDeg A' + polyDeg B' = d := by
    have hm_deg := (polyDeg_mul hA'ne hB'ne).2.1
    rw [← polyDeg_eq_of_PolyEq hP, hdeg] at hm_deg
    exact hm_deg.symm
  have hleadP : polyCoeff P d = polyCoeff A' (polyDeg A') * polyCoeff B' (polyDeg B') := by
    have hneP : polyTrim P ≠ [] := by intro h; simp [polyDeg, h] at hdeg; omega
    rw [← hdeg, polyCoeff_deg_eq_lead P hneP, polyLead_eq_of_PolyEq hP,
        (polyDeg_mul hA'ne hB'ne).2.2,
        polyCoeff_deg_eq_lead A' hA'ne, polyCoeff_deg_eq_lead B' hB'ne]
  have hA'top : ¬ (Int.ofNat p ∣ polyCoeff A' (polyDeg A')) := by
    rintro ⟨u, hu⟩; apply htop; rw [hleadP, hu]; exact ⟨u * polyCoeff B' (polyDeg B'), by grind⟩
  have hB'top : ¬ (Int.ofNat p ∣ polyCoeff B' (polyDeg B')) := by
    rintro ⟨v, hv⟩; apply htop; rw [hleadP, hv]; exact ⟨polyCoeff A' (polyDeg A') * v, by grind⟩
  obtain ⟨im, him_nd, him_min⟩ := exists_min_nondiv_coeff ⟨polyDeg A', hA'top⟩
  obtain ⟨jm, hjm_nd, hjm_min⟩ := exists_min_nondiv_coeff ⟨polyDeg B', hB'top⟩
  have him_le : im ≤ polyDeg A' := by
    by_contra hgt; exact him_nd ⟨0, by rw [polyCoeff_gt_deg A' im (by omega)]; simp⟩
  have hjm_le : jm ≤ polyDeg B' := by
    by_contra hgt; exact hjm_nd ⟨0, by rw [polyCoeff_gt_deg B' jm (by omega)]; simp⟩
  have hij_eq_d : im + jm = d := by
    by_contra hne_d
    have hlt_d : im + jm < d := by omega
    have hdvd_P := hlow (im + jm) hlt_d
    rw [hP (im + jm), polyCoeff_mul] at hdvd_P
    let term (i : Nat) : Int := polyCoeff A' i * polyCoeff B' (im + jm - i)
    let rest (i : Nat) : Int := if i == im then 0 else term i
    have hdecomp : finSumInt (im + jm + 1) term =
        finSumInt (im + jm + 1) rest + polyCoeff A' im * polyCoeff B' jm := by
      have hsingle : polyCoeff A' im * polyCoeff B' jm =
          finSumInt (im + jm + 1) (fun i => if i == im then term i else 0) := by
        symm
        rw [finSumInt_eq_single im (by omega)]
        · simp [term]
        · intro i _ hne
          have hf : (i == im) = false := by
            cases h : (i == im)
            · rfl
            · exact False.elim (hne (eq_of_beq h))
          rw [hf]; rfl
      rw [hsingle, ← finSumInt_add]
      apply finSumInt_congr
      intro i _; dsimp only [rest]; cases (i == im) <;> simp
    change Int.ofNat p ∣ finSumInt (im + jm + 1) term at hdvd_P
    rw [hdecomp] at hdvd_P
    have hrest : Int.ofNat p ∣ finSumInt (im + jm + 1) rest := by
      apply finSumInt_dvd
      intro i _
      dsimp only [rest, term]
      by_cases heq_i : i = im
      · subst heq_i; simp
      · have hf : (i == im) = false := by
          cases h : (i == im)
          · rfl
          · exact False.elim (heq_i (eq_of_beq h))
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hltA : i < im
        · obtain ⟨u, hu⟩ := him_min i hltA
          exact ⟨u * polyCoeff B' (im + jm - i), by rw [hu]; grind⟩
        · have hltB : im + jm - i < jm := by omega
          obtain ⟨v, hv⟩ := hjm_min (im + jm - i) hltB
          exact ⟨polyCoeff A' i * v, by rw [hv]; grind⟩
    obtain ⟨u1, hu1⟩ := hdvd_P
    obtain ⟨u2, hu2⟩ := hrest
    have hmid_p : Int.ofNat p ∣ polyCoeff A' im * polyCoeff B' jm := ⟨u1 - u2, by grind⟩
    rcases int_prime_dvd_mul hp hmid_p with h1 | h2
    · exact him_nd h1
    · exact hjm_nd h2
  have him_eq : im = polyDeg A' := by omega
  have hjm_eq : jm = polyDeg B' := by omega
  subst him_eq; subst hjm_eq
  obtain ⟨uA, huA⟩ := him_min 0 (by omega)
  obtain ⟨uB, huB⟩ := hjm_min 0 (by omega)
  have hP0 := hP 0
  rw [polyCoeff_mul] at hP0
  simp only [finSumInt, Nat.sub_zero, Int.zero_add] at hP0
  apply h0
  rw [hP0, huA, huB]
  refine ⟨uA * uB, ?_⟩
  push_cast; grind


/-! ### Exact `p`-Adic Valuation & Dumas Single-Segment Newton Polygon Irreducibility -/

def natVp (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ (n + 1) then
      have : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) h.1
      natVp p ((n + 1) / p) + 1
    else 0

def intVp (p : Nat) (z : Int) : Nat :=
  natVp p z.natAbs

theorem natVp_spec {p : Nat} (hp : IsNatPrime p) :
    ∀ n : Nat, 1 ≤ n →
      ∃ q : Nat, 1 ≤ q ∧ ¬ (p ∣ q) ∧ n = natPow p (natVp p n) * q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    cases n with
    | zero => omega
    | succ m =>
      unfold natVp
      split
      · next hcond =>
        have hd : p ∣ (m + 1) := hcond.2
        have hdiv_mul : p * ((m + 1) / p) = m + 1 := Nat.mul_div_cancel' hd
        have hq_pos : 1 ≤ (m + 1) / p := by
          by_contra h0
          have hz : (m + 1) / p = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, Nat.mul_zero] at hdiv_mul; omega
        have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) hp.1
        obtain ⟨q, hq1, hq_nd, hrec⟩ := ih ((m + 1) / p) hlt hq_pos
        refine ⟨q, hq1, hq_nd, ?_⟩
        rw [natPow_succ, Nat.mul_assoc, ← hrec, hdiv_mul]
      · next hcond =>
        have hd : ¬ (p ∣ (m + 1)) := fun h => hcond ⟨hp.1, h⟩
        rw [natPow_zero]
        exact ⟨m + 1, hn1, hd, (Nat.one_mul (m + 1)).symm⟩

theorem prime_pow_unique {p : Nat} (hp : IsNatPrime p) :
    ∀ (v1 v2 q1 q2 : Nat),
      ¬ (p ∣ q1) → ¬ (p ∣ q2) →
      natPow p v1 * q1 = natPow p v2 * q2 → v1 = v2
  | 0, 0, _, _, _, _, _ => rfl
  | 0, v2 + 1, q1, q2, hq1, _, heq => by
    exfalso
    simp only [natPow_zero, Nat.one_mul, natPow_succ, Nat.mul_assoc] at heq
    exact hq1 ⟨natPow p v2 * q2, heq⟩
  | v1 + 1, 0, q1, q2, _, hq2, heq => by
    exfalso
    simp only [natPow_zero, Nat.one_mul, natPow_succ, Nat.mul_assoc] at heq
    exact hq2 ⟨natPow p v1 * q1, heq.symm⟩
  | v1 + 1, v2 + 1, q1, q2, hq1, hq2, heq => by
    simp only [natPow_succ, Nat.mul_assoc] at heq
    have hp_pos : 0 < p := by have := hp.1; omega
    have hcancel := Nat.eq_of_mul_eq_mul_left hp_pos heq
    exact congrArg Nat.succ (prime_pow_unique hp v1 v2 q1 q2 hq1 hq2 hcancel)

theorem intVp_eq_of_decomp {p : Nat} (hp : IsNatPrime p) {z : Int} {v : Nat}
    (hz : z ≠ 0)
    (hdvd : Int.ofNat (natPow p v) ∣ z)
    (hndvd : ¬ (Int.ofNat (natPow p (v + 1)) ∣ z)) :
    intVp p z = v := by
  have habs_pos : 1 ≤ z.natAbs := by
    have := Int.natAbs_ne_zero.mpr hz; omega
  obtain ⟨q, hq1, hq_nd, hspec⟩ := natVp_spec hp z.natAbs habs_pos
  rw [int_dvd_iff_natAbs_dvd] at hdvd hndvd
  obtain ⟨q', hq'⟩ := hdvd
  have hq'_nd : ¬ (p ∣ q') := by
    rintro ⟨u, hu⟩
    apply hndvd
    rw [hq', hu, natPow_succ]
    refine ⟨u, ?_⟩
    grind
  unfold intVp
  exact prime_pow_unique hp (natVp p z.natAbs) v q q' hq_nd hq'_nd (hspec.symm.trans hq')

theorem intVp_dvd_self {p : Nat} (hp : IsNatPrime p) (z : Int) :
    Int.ofNat (natPow p (intVp p z)) ∣ z := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, by simp⟩
  · rw [int_dvd_iff_natAbs_dvd]
    have habs_pos : 1 ≤ z.natAbs := by have := Int.natAbs_ne_zero.mpr hz; omega
    obtain ⟨q, _, _, hspec⟩ := natVp_spec hp z.natAbs habs_pos
    exact ⟨q, hspec⟩

theorem intVp_not_dvd_succ {p : Nat} (hp : IsNatPrime p) {z : Int} (hz : z ≠ 0) :
    ¬ (Int.ofNat (natPow p (intVp p z + 1)) ∣ z) := by
  rw [int_dvd_iff_natAbs_dvd]
  rintro ⟨u, hu⟩
  have habs_pos : 1 ≤ z.natAbs := by have := Int.natAbs_ne_zero.mpr hz; omega
  obtain ⟨q, _, hq_nd, hspec⟩ := natVp_spec hp z.natAbs habs_pos
  rw [natPow_succ] at hu
  have heq : natPow p (natVp p z.natAbs) * q = natPow p (natVp p z.natAbs) * (p * u) := by
    unfold intVp at hu
    rw [← hspec, hu]; grind
  have hpow_pos : 0 < natPow p (natVp p z.natAbs) := by
    have := natPow_pos (by have := hp.1; omega : 1 ≤ p) (natVp p z.natAbs); omega
  have hqu := Nat.eq_of_mul_eq_mul_left hpow_pos heq
  exact hq_nd ⟨u, hqu⟩

theorem intVp_ge_of_dvd {p : Nat} (hp : IsNatPrime p) {z : Int} {v : Nat}
    (hz : z ≠ 0) (hdvd : Int.ofNat (natPow p v) ∣ z) :
    v ≤ intVp p z := by
  by_contra hlt
  have hle : intVp p z + 1 ≤ v := by omega
  obtain ⟨r, hr⟩ : ∃ r, v = (intVp p z + 1) + r := ⟨v - (intVp p z + 1), by omega⟩
  rw [hr, natPow_add] at hdvd
  obtain ⟨u, hu⟩ := hdvd
  apply intVp_not_dvd_succ hp hz
  refine ⟨Int.ofNat (natPow p r) * u, ?_⟩
  rw [hu]; push_cast; grind

theorem intVp_mul {p : Nat} (hp : IsNatPrime p) {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) :
    intVp p (a * b) = intVp p a + intVp p b := by
  have ha_abs : 1 ≤ a.natAbs := by have := Int.natAbs_ne_zero.mpr ha; omega
  have hb_abs : 1 ≤ b.natAbs := by have := Int.natAbs_ne_zero.mpr hb; omega
  obtain ⟨qa, _, hqa_nd, hsa⟩ := natVp_spec hp a.natAbs ha_abs
  obtain ⟨qb, _, hqb_nd, hsb⟩ := natVp_spec hp b.natAbs hb_abs
  have hab_abs : 1 ≤ (a * b).natAbs := by
    have := Int.natAbs_ne_zero.mpr (Int.mul_ne_zero ha hb); omega
  obtain ⟨qab, _, hqab_nd, hsab⟩ := natVp_spec hp (a * b).natAbs hab_abs
  have hprod_nd : ¬ (p ∣ qa * qb) := by
    intro hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact hqa_nd h1
    · exact hqb_nd h2
  have heq : natPow p (natVp p (a * b).natAbs) * qab =
      natPow p (natVp p a.natAbs + natVp p b.natAbs) * (qa * qb) := by
    rw [← hsab, Int.natAbs_mul, hsa, hsb, natPow_add]
    grind
  exact prime_pow_unique hp _ _ qab (qa * qb) hqab_nd hprod_nd heq

def dumasWeight (p d e : Nat) (A : IntPoly) (i : Nat) : Int :=
  Int.ofNat d * Int.ofNat (intVp p (polyCoeff A i)) - Int.ofNat i * Int.ofNat e

theorem exists_min_dumas_weight (p d e : Nat) (A : IntPoly) (h0 : polyCoeff A 0 ≠ 0) :
    ∀ N : Nat,
      ∃ i0 : Nat, i0 ≤ N ∧ polyCoeff A i0 ≠ 0 ∧
        (∀ i : Nat, i ≤ N → polyCoeff A i ≠ 0 →
          dumasWeight p d e A i0 ≤ dumasWeight p d e A i) ∧
        (∀ i : Nat, i < i0 → polyCoeff A i ≠ 0 →
          dumasWeight p d e A i0 < dumasWeight p d e A i)
  | 0 =>
    ⟨0, Nat.le_refl 0, h0,
     fun i hi _ => by
       have hi0 : i = 0 := by omega
       subst hi0
       exact Int.le_refl _,
     fun i hi _ => by omega⟩
  | m + 1 => by
    obtain ⟨i0, hi0_le, hi0_nz, hi0_min, hi0_strict⟩ := exists_min_dumas_weight p d e A h0 m
    by_cases hnew : polyCoeff A (m + 1) ≠ 0 ∧
        dumasWeight p d e A (m + 1) < dumasWeight p d e A i0
    · refine ⟨m + 1, Nat.le_refl _, hnew.1, ?_, ?_⟩
      · intro i hi hnz
        by_cases heq : i = m + 1
        · subst heq; omega
        · have := hi0_min i (by omega) hnz
          have := hnew.2
          omega
      · intro i hi hnz
        have := hi0_min i (by omega) hnz
        have := hnew.2
        omega
    · refine ⟨i0, by omega, hi0_nz, ?_, hi0_strict⟩
      intro i hi hnz
      by_cases heq : i = m + 1
      · subst heq
        have hnot_lt : ¬ (dumasWeight p d e A (m + 1) < dumasWeight p d e A i0) :=
          fun hlt => hnew ⟨hnz, hlt⟩
        omega
      · exact hi0_min i (by omega) hnz

/-- **Dumas's Single-Segment Newton Polygon Irreducibility Criterion**:
    If `deg P = d >= 1`, `p ∤ P_0`, `P_d ≠ 0` with `v_p(P_d) = e >= 1`, `gcd(e, d) = 1`,
    and every nonzero interior coefficient `P_k` (`1 <= k < d`) satisfies `k * e < d * v_p(P_k)`,
    then `P` is irreducible over `ℚ`. -/
theorem irreducible_of_dumas_single_segment {P : IntPoly} {p d e : Nat}
    (hp : IsNatPrime p) (hd1 : 1 ≤ d) (hdeg : polyDeg P = d)
    (_he1 : 1 ≤ e) (hcop : Nat.Coprime e d)
    (h0 : ¬ (Int.ofNat p ∣ polyCoeff P 0))
    (htop_ne : polyCoeff P d ≠ 0) (htop_vp : intVp p (polyCoeff P d) = e)
    (hmid : ∀ k : Nat, 1 ≤ k → k < d → polyCoeff P k ≠ 0 →
      k * e < d * intVp p (polyCoeff P k)) :
    IsIrreducibleQPoly P := by
  refine ⟨by omega, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
  have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
  obtain ⟨A', B', hA'ne, hB'ne, hdA', hdB', hP⟩ := gauss_int_factorization hm hAne hBne heq
  have hd_sum : polyDeg A' + polyDeg B' = d := by
    have hm_deg := (polyDeg_mul hA'ne hB'ne).2.1
    rw [← polyDeg_eq_of_PolyEq hP, hdeg] at hm_deg
    exact hm_deg.symm
  have hP0 := hP 0
  rw [polyCoeff_mul] at hP0
  simp only [finSumInt, Nat.sub_zero, Int.zero_add] at hP0
  have hA'0_nd : ¬ (Int.ofNat p ∣ polyCoeff A' 0) := by
    rintro ⟨u, hu⟩; apply h0; rw [hP0, hu]; exact ⟨u * polyCoeff B' 0, by grind⟩
  have hB'0_nd : ¬ (Int.ofNat p ∣ polyCoeff B' 0) := by
    rintro ⟨v, hv⟩; apply h0; rw [hP0, hv]; exact ⟨polyCoeff A' 0 * v, by grind⟩
  have hA'0_nz : polyCoeff A' 0 ≠ 0 := fun hz => hA'0_nd ⟨0, by rw [hz, Int.mul_zero]⟩
  have hB'0_nz : polyCoeff B' 0 ≠ 0 := fun hz => hB'0_nd ⟨0, by rw [hz, Int.mul_zero]⟩
  have hvpA0 : intVp p (polyCoeff A' 0) = 0 := by
    apply intVp_eq_of_decomp hp hA'0_nz ⟨polyCoeff A' 0, by simp [natPow]⟩
    simpa [natPow] using hA'0_nd
  have hvpB0 : intVp p (polyCoeff B' 0) = 0 := by
    apply intVp_eq_of_decomp hp hB'0_nz ⟨polyCoeff B' 0, by simp [natPow]⟩
    simpa [natPow] using hB'0_nd
  obtain ⟨i0, hi0_le, hi0_nz, hi0_min, hi0_strict⟩ :=
    exists_min_dumas_weight p d e A' hA'0_nz (polyDeg A')
  obtain ⟨j0, hj0_le, hj0_nz, hj0_min, hj0_strict⟩ :=
    exists_min_dumas_weight p d e B' hB'0_nz (polyDeg B')
  let v0 := intVp p (polyCoeff A' i0 * polyCoeff B' j0)
  have hv0_eq : v0 = intVp p (polyCoeff A' i0) + intVp p (polyCoeff B' j0) :=
    intVp_mul hp hi0_nz hj0_nz
  -- Every other term a_i * b_j with i + j = i0 + j0 is divisible by p^(v0 + 1)!
  let k0 := i0 + j0
  let term (i : Nat) : Int := polyCoeff A' i * polyCoeff B' (k0 - i)
  let rest (i : Nat) : Int := if i == i0 then 0 else term i
  have hrest_dvd : Int.ofNat (natPow p (v0 + 1)) ∣ finSumInt (k0 + 1) rest := by
    apply finSumInt_dvd
    intro i hi_lt
    dsimp only [rest, term]
    by_cases heq_i : i = i0
    · subst heq_i; simp
    · have hf : (i == i0) = false := by
        cases h : (i == i0)
        · rfl
        · exact False.elim (heq_i (eq_of_beq h))
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hAi0 : polyCoeff A' i = 0
      · rw [hAi0, Int.zero_mul]; exact ⟨0, by simp⟩
      · by_cases hBj0 : polyCoeff B' (k0 - i) = 0
        · rw [hBj0, Int.mul_zero]; exact ⟨0, by simp⟩
        · have hi_leA : i ≤ polyDeg A' := by
            by_contra hgt; exact hAi0 (polyCoeff_gt_deg A' i (by omega))
          have hj_leB : k0 - i ≤ polyDeg B' := by
            by_contra hgt; exact hBj0 (polyCoeff_gt_deg B' (k0 - i) (by omega))
          have hw_strict : dumasWeight p d e A' i0 + dumasWeight p d e B' j0 <
              dumasWeight p d e A' i + dumasWeight p d e B' (k0 - i) := by
            by_cases hlt : i < i0
            · have h1 := hi0_strict i hlt hAi0
              have h2 := hj0_min (k0 - i) hj_leB hBj0
              omega
            · have hj_lt : k0 - i < j0 := by omega
              have h1 := hi0_min i hi_leA hAi0
              have h2 := hj0_strict (k0 - i) hj_lt hBj0
              omega
          dsimp only [dumasWeight] at hw_strict
          have hk0_cast : Int.ofNat i + Int.ofNat (k0 - i) = Int.ofNat i0 + Int.ofNat j0 := by
            have : i + (k0 - i) = i0 + j0 := by dsimp [k0]; omega
            simp only [Int.ofNat_eq_natCast]; omega
          have hvp_gt : v0 + 1 ≤ intVp p (polyCoeff A' i * polyCoeff B' (k0 - i)) := by
            rw [hv0_eq, intVp_mul hp hAi0 hBj0]
            have hmul_lt : Int.ofNat d * (Int.ofNat (intVp p (polyCoeff A' i0)) +
                Int.ofNat (intVp p (polyCoeff B' j0))) <
                Int.ofNat d * (Int.ofNat (intVp p (polyCoeff A' i)) +
                Int.ofNat (intVp p (polyCoeff B' (k0 - i)))) := by
              have hlin : (Int.ofNat i + Int.ofNat (k0 - i)) * Int.ofNat e =
                  (Int.ofNat i0 + Int.ofNat j0) * Int.ofNat e := by rw [hk0_cast]
              grind
            by_contra hnot
            have hle : intVp p (polyCoeff A' i) + intVp p (polyCoeff B' (k0 - i)) ≤
                intVp p (polyCoeff A' i0) + intVp p (polyCoeff B' j0) := by omega
            have hle_int : Int.ofNat d * (Int.ofNat (intVp p (polyCoeff A' i)) +
                Int.ofNat (intVp p (polyCoeff B' (k0 - i)))) ≤
                Int.ofNat d * (Int.ofNat (intVp p (polyCoeff A' i0)) +
                Int.ofNat (intVp p (polyCoeff B' j0))) := by
              apply Int.mul_le_mul_of_nonneg_left
              · simp only [Int.ofNat_eq_natCast]; omega
              · simp only [Int.ofNat_eq_natCast]; omega
            omega
          obtain ⟨r, hr⟩ : ∃ r, intVp p (polyCoeff A' i * polyCoeff B' (k0 - i)) = (v0 + 1) + r :=
            ⟨intVp p (polyCoeff A' i * polyCoeff B' (k0 - i)) - (v0 + 1), by omega⟩
          have hd_self := intVp_dvd_self hp (polyCoeff A' i * polyCoeff B' (k0 - i))
          rw [hr, natPow_add] at hd_self
          obtain ⟨u, hu⟩ := hd_self
          exact ⟨Int.ofNat (natPow p r) * u, by rw [hu]; push_cast; grind⟩
  have hPk0_eq : polyCoeff P k0 =
      finSumInt (k0 + 1) rest + polyCoeff A' i0 * polyCoeff B' j0 := by
    rw [hP k0, polyCoeff_mul]
    have hsingle : polyCoeff A' i0 * polyCoeff B' j0 =
        finSumInt (k0 + 1) (fun i => if i == i0 then term i else 0) := by
      symm
      rw [finSumInt_eq_single i0 (by omega)]
      · have hsub : k0 - i0 = j0 := by omega
        simp [term, hsub]
      · intro i _ hne
        have hf : (i == i0) = false := by
          cases h : (i == i0)
          · rfl
          · exact False.elim (hne (eq_of_beq h))
        rw [hf]; rfl
    rw [hsingle, ← finSumInt_add]
    apply finSumInt_congr
    intro i _; dsimp only [rest, term]; cases (i == i0) <;> simp
  have hPk0_nz : polyCoeff P k0 ≠ 0 := by
    intro hz
    rw [hz] at hPk0_eq
    obtain ⟨u, hu⟩ := hrest_dvd
    apply intVp_not_dvd_succ hp (Int.mul_ne_zero hi0_nz hj0_nz)
    exact ⟨-u, by grind⟩
  have hPk0_vp : intVp p (polyCoeff P k0) = v0 := by
    apply intVp_eq_of_decomp hp hPk0_nz
    · rw [hPk0_eq]
      obtain ⟨u1, hu1⟩ := hrest_dvd
      obtain ⟨u2, hu2⟩ := intVp_dvd_self hp (polyCoeff A' i0 * polyCoeff B' j0)
      rw [natPow_succ] at hu1
      refine ⟨Int.ofNat p * u1 + u2, ?_⟩
      change finSumInt (k0 + 1) rest + polyCoeff A' i0 * polyCoeff B' j0 =
             Int.ofNat (natPow p v0) * (Int.ofNat p * u1 + u2)
      have hv0_def : intVp p (polyCoeff A' i0 * polyCoeff B' j0) = v0 := rfl
      rw [hv0_def] at hu2
      rw [hu1, hu2]; push_cast; grind
    · rintro ⟨u1, hu1⟩
      obtain ⟨u2, hu2⟩ := hrest_dvd
      apply intVp_not_dvd_succ hp (Int.mul_ne_zero hi0_nz hj0_nz)
      exact ⟨u1 - u2, by grind⟩
  -- Compare weights at 0, k0, and d!
  have hwA0 : dumasWeight p d e A' i0 ≤ 0 := by
    have h := hi0_min 0 (Nat.zero_le _) hA'0_nz
    dsimp [dumasWeight] at h; rw [hvpA0] at h; simp at h; exact h
  have hwB0 : dumasWeight p d e B' j0 ≤ 0 := by
    have h := hj0_min 0 (Nat.zero_le _) hB'0_nz
    dsimp [dumasWeight] at h; rw [hvpB0] at h; simp at h; exact h
  have hk0_le_d : k0 ≤ d := by omega
  have hwPk0_nonneg : 0 ≤ Int.ofNat d * Int.ofNat v0 - Int.ofNat k0 * Int.ofNat e := by
    rw [← hPk0_vp]
    by_cases hk0_zero : k0 = 0
    · rw [hk0_zero]
      have hvpP0 : intVp p (polyCoeff P 0) = 0 := by
        apply intVp_eq_of_decomp hp (by rw [hP0]; exact Int.mul_ne_zero hA'0_nz hB'0_nz)
          ⟨polyCoeff P 0, by simp [natPow]⟩
        simpa [natPow] using h0
      rw [hvpP0]; simp
    · by_cases hk0_d : k0 = d
      · rw [hk0_d, htop_vp]; omega
      · have hgt := hmid k0 (by omega) (by omega) hPk0_nz
        have hgt_int : Int.ofNat (k0 * e) < Int.ofNat (d * intVp p (polyCoeff P k0)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        simp only [Int.ofNat_eq_natCast] at hgt_int ⊢
        push_cast at hgt_int
        omega
  have hw_eq_sum : Int.ofNat d * Int.ofNat v0 - Int.ofNat k0 * Int.ofNat e =
      dumasWeight p d e A' i0 + dumasWeight p d e B' j0 := by
    dsimp [dumasWeight, k0]
    rw [hv0_eq]
    push_cast
    grind
  have hwA_zero : dumasWeight p d e A' i0 = 0 := by omega
  have hwB_zero : dumasWeight p d e B' j0 = 0 := by omega
  -- Now look at leading terms of A' and B'!
  have hA'top_nz : polyCoeff A' (polyDeg A') ≠ 0 := by
    rw [polyCoeff_deg_eq_lead A' hA'ne]; exact polyLead_ne_zero hA'ne
  have hB'top_nz : polyCoeff B' (polyDeg B') ≠ 0 := by
    rw [polyCoeff_deg_eq_lead B' hB'ne]; exact polyLead_ne_zero hB'ne
  have hleadP : polyCoeff P d =
      polyCoeff A' (polyDeg A') * polyCoeff B' (polyDeg B') := by
    have hneP : polyTrim P ≠ [] := polyTrim_ne_nil_of_coeff_ne_zero htop_ne
    rw [← hdeg, polyCoeff_deg_eq_lead P hneP, polyLead_eq_of_PolyEq hP,
        (polyDeg_mul hA'ne hB'ne).2.2,
        polyCoeff_deg_eq_lead A' hA'ne, polyCoeff_deg_eq_lead B' hB'ne]
  have hvp_top_sum : intVp p (polyCoeff A' (polyDeg A')) +
      intVp p (polyCoeff B' (polyDeg B')) = e := by
    rw [← intVp_mul hp hA'top_nz hB'top_nz, ← hleadP, htop_vp]
  have hwA_top_ge : 0 ≤ dumasWeight p d e A' (polyDeg A') := by
    have := hi0_min (polyDeg A') (Nat.le_refl _) hA'top_nz; omega
  have hwB_top_ge : 0 ≤ dumasWeight p d e B' (polyDeg B') := by
    have := hj0_min (polyDeg B') (Nat.le_refl _) hB'top_nz; omega
  have hw_top_sum_zero :
      dumasWeight p d e A' (polyDeg A') + dumasWeight p d e B' (polyDeg B') = 0 := by
    dsimp [dumasWeight]
    have hv_c : Int.ofNat (intVp p (polyCoeff A' (polyDeg A'))) +
        Int.ofNat (intVp p (polyCoeff B' (polyDeg B'))) = Int.ofNat e := by
      rw [← hvp_top_sum]; rfl
    have hd_c : Int.ofNat (polyDeg A') + Int.ofNat (polyDeg B') = Int.ofNat d := by
      rw [← hd_sum]; rfl
    grind
  have hwA_top_zero : dumasWeight p d e A' (polyDeg A') = 0 := by omega
  have hmul_eq : d * intVp p (polyCoeff A' (polyDeg A')) = polyDeg A' * e := by
    have hz : Int.ofNat (d * intVp p (polyCoeff A' (polyDeg A'))) -
        Int.ofNat (polyDeg A' * e) = 0 := hwA_top_zero
    have h_int : Int.ofNat (d * intVp p (polyCoeff A' (polyDeg A'))) =
        Int.ofNat (polyDeg A' * e) := by omega
    exact Int.ofNat.inj h_int
  have hdvd_degA : d ∣ polyDeg A' := by
    have hdvd_prod : d ∣ e * polyDeg A' := by
      rw [Nat.mul_comm e (polyDeg A')]
      exact ⟨intVp p (polyCoeff A' (polyDeg A')), hmul_eq.symm⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd_prod
  have hle_d : d ≤ polyDeg A' := Nat.le_of_dvd (by omega) hdvd_degA
  omega

/-! ### Bidirectional Linear Substitution Invariance (`X ↦ α X + β`, `α ≠ 0`) -/

def polyScalePowAux (α acc : Int) : IntPoly → IntPoly
  | [] => []
  | c :: cs => (c * acc) :: polyScalePowAux α (acc * α) cs

def polyScalePow (α : Int) (P : IntPoly) : IntPoly :=
  polyScalePowAux α 1 P

theorem polyCoeff_scalePowAux : ∀ (P : IntPoly) (α acc : Int) (k : Nat),
    polyCoeff (polyScalePowAux α acc P) k = polyCoeff P k * (acc * intPow α k)
  | [], _, _, _ => by simp [polyScalePowAux]
  | c :: _, _, acc, 0 => by simp [polyScalePowAux]
  | _ :: cs, α, acc, k + 1 => by
    simp only [polyScalePowAux, polyCoeff_cons_succ, polyCoeff_scalePowAux cs α (acc * α) k,
               intPow_succ]
    grind

theorem polyCoeff_scalePow (α : Int) (P : IntPoly) (k : Nat) :
    polyCoeff (polyScalePow α P) k = polyCoeff P k * intPow α k := by
  unfold polyScalePow
  rw [polyCoeff_scalePowAux, Int.one_mul]

theorem polyComp_monom_linear_eq_scalePow (α : Int) (P : IntPoly) :
    PolyEq (polyComp P [0, α]) (polyScalePow α P) := by
  induction P with
  | nil =>
    intro k; simp [polyComp, polyScalePow, polyScalePowAux]
  | cons c cs ih =>
    intro k
    rw [polyComp_cons, polyCoeff_add, polyCoeff_scalePow]
    have hmul : PolyEq (polyMul [0, α] (polyComp cs [0, α]))
        (0 :: polyScale α (polyScalePow α cs)) := by
      apply PolyEq.trans (PolyEq.mul_right [0, α] ih)
      intro idx
      rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
      cases idx with
      | zero => rfl
      | succ j =>
        simp only [polyCoeff_cons_succ]
        rw [polyMul_cons, polyCoeff_add, polyCoeff_scale]
        have hz : polyCoeff (0 :: polyMul [] (polyScalePow α cs)) j = 0 := by cases j <;> rfl
        rw [hz, Int.add_zero]
    rw [hmul k]
    cases k with
    | zero => simp
    | succ j =>
      change 0 + polyCoeff (polyScale α (polyScalePow α cs)) j =
             polyCoeff cs j * intPow α (j + 1)
      rw [Int.zero_add, polyCoeff_scale, polyCoeff_scalePow, intPow_succ]
      grind

def polyBuildRange (f : Nat → Int) : Nat → IntPoly
  | 0 => [f 0]
  | m + 1 => polyAdd (polyBuildRange f m) (polyScale (f (m + 1)) (polyPow [0, 1] (m + 1)))

theorem polyCoeff_pow_X : ∀ (m k : Nat),
    polyCoeff (polyPow [0, 1] m) k = if k = m then 1 else 0
  | 0, k => by cases k <;> rfl
  | m + 1, 0 => by
    unfold polyPow
    rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul]; rfl
  | m + 1, k + 1 => by
    unfold polyPow
    rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add,
        polyCoeff_cons_succ, polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.one_mul]
    have hz : polyCoeff (0 :: polyMul [] (polyPow [0, 1] m)) k = 0 := by cases k <;> rfl
    rw [hz, Int.add_zero, polyCoeff_pow_X m k]
    by_cases h : k = m
    · subst h; simp
    · simp [h]

theorem polyCoeff_buildRange (f : Nat → Int) : ∀ (N k : Nat),
    polyCoeff (polyBuildRange f N) k = if k ≤ N then f k else 0
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, k => by
    unfold polyBuildRange
    rw [polyCoeff_add, polyCoeff_buildRange f m k, polyCoeff_scale, polyCoeff_pow_X]
    by_cases h1 : k ≤ m
    · have h2 : k ≤ m + 1 := by omega
      have hne : k ≠ m + 1 := by omega
      simp [h1, h2, hne]
    · by_cases heq : k = m + 1
      · subst heq
        have hnot : ¬ (m + 1 ≤ m) := by omega
        simp [hnot]
      · have hnot2 : ¬ (k ≤ m + 1) := by omega
        simp [h1, heq, hnot2]

/-- Counter-scaling `C_{α, d}(P)` with `k`-th coefficient `P_k * α^(d - k)` for `k <= d`. -/
def polyCounterScale (α : Int) (d : Nat) (P : IntPoly) : IntPoly :=
  polyBuildRange (fun k => polyCoeff P k * intPow α (d - k)) d

theorem polyCoeff_counterScale (α : Int) (d : Nat) (P : IntPoly) (k : Nat) :
    polyCoeff (polyCounterScale α d P) k =
      if k ≤ d then polyCoeff P k * intPow α (d - k) else 0 :=
  polyCoeff_buildRange _ d k

theorem polyDeg_counterScale {α : Int} (_hα : α ≠ 0) {P : IntPoly} (hP : polyTrim P ≠ []) :
    polyDeg (polyCounterScale α (polyDeg P) P) = polyDeg P := by
  let d := polyDeg P
  have htop : polyCoeff (polyCounterScale α d P) d ≠ 0 := by
    rw [polyCoeff_counterScale]
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, intPow_zero, Int.mul_one]
    rw [polyCoeff_deg_eq_lead P hP]
    exact polyLead_ne_zero hP
  have hgt : ∀ k : Nat, d < k → polyCoeff (polyCounterScale α d P) k = 0 := by
    intro k hk
    rw [polyCoeff_counterScale]
    have hnot : ¬ (k ≤ d) := by omega
    simp [hnot]
  exact (polyDeg_eq_of_lead htop hgt).1

theorem polyCounterScale_mul (α : Int) {A B : IntPoly}
    (_hA : polyTrim A ≠ []) (_hB : polyTrim B ≠ []) :
    PolyEq (polyCounterScale α (polyDeg A + polyDeg B) (polyMul A B))
           (polyMul (polyCounterScale α (polyDeg A) A)
                    (polyCounterScale α (polyDeg B) B)) := by
  intro k
  rw [polyCoeff_counterScale, polyCoeff_mul, polyCoeff_mul]
  by_cases hle : k ≤ polyDeg A + polyDeg B
  · simp only [hle, ↓reduceIte]
    have hmul_r : finSumInt (k + 1) (fun i => polyCoeff A i * polyCoeff B (k - i)) *
        intPow α (polyDeg A + polyDeg B - k) =
        finSumInt (k + 1) (fun i =>
          (polyCoeff A i * polyCoeff B (k - i)) * intPow α (polyDeg A + polyDeg B - k)) := by
      rw [Int.mul_comm, ← finSumInt_mul_left]
      apply finSumInt_congr
      intro i _; exact Int.mul_comm _ _
    rw [hmul_r]
    apply finSumInt_congr
    intro i hi
    rw [polyCoeff_counterScale, polyCoeff_counterScale]
    by_cases hiA : i ≤ polyDeg A
    · by_cases hjB : k - i ≤ polyDeg B
      · simp only [hiA, hjB, ↓reduceIte]
        have hexp : (polyDeg A - i) + (polyDeg B - (k - i)) = polyDeg A + polyDeg B - k := by omega
        have hpow : intPow α (polyDeg A + polyDeg B - k) =
            intPow α (polyDeg A - i) * intPow α (polyDeg B - (k - i)) := by
          rw [← hexp, intPow_add]
        rw [hpow]
        grind
      · simp only [hiA, hjB, ↓reduceIte, Int.mul_zero]
        rw [polyCoeff_gt_deg B (k - i) (by omega), Int.mul_zero, Int.zero_mul]
    · simp only [hiA, ↓reduceIte, Int.zero_mul]
      rw [polyCoeff_gt_deg A i (by omega), Int.zero_mul, Int.zero_mul]
  · simp only [hle, ↓reduceIte]
    symm
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (k + 1)
    · intro i _
      rw [polyCoeff_counterScale, polyCoeff_counterScale]
      by_cases hiA : i ≤ polyDeg A
      · have hjB : ¬ (k - i ≤ polyDeg B) := by omega
        simp only [hiA, hjB, ↓reduceIte, Int.mul_zero]
      · simp only [hiA, ↓reduceIte, Int.zero_mul]

theorem polyCounterScale_scalePow (α : Int) {P : IntPoly} {d : Nat}
    (hdeg : polyDeg P ≤ d) :
    PolyEq (polyCounterScale α d (polyScalePow α P))
           (polyScale (intPow α d) P) := by
  intro k
  rw [polyCoeff_counterScale, polyCoeff_scale, polyCoeff_scalePow]
  by_cases hle : k ≤ d
  · simp only [hle, ↓reduceIte]
    have hpow : intPow α k * intPow α (d - k) = intPow α d := by
      rw [← intPow_add]
      have : k + (d - k) = d := by omega
      rw [this]
    have h1 : (polyCoeff P k * intPow α k) * intPow α (d - k) =
        polyCoeff P k * (intPow α k * intPow α (d - k)) := by grind
    rw [h1, hpow, Int.mul_comm]
  · simp only [hle, ↓reduceIte]
    rw [polyCoeff_gt_deg P k (by omega), Int.mul_zero]

theorem polyDeg_scalePow {α : Int} (hα : α ≠ 0) (P : IntPoly) :
    polyDeg (polyScalePow α P) = polyDeg P := by
  by_cases hnil : polyTrim P = []
  · have h0 : PolyEq (polyScalePow α P) [] := by
      intro k; rw [polyCoeff_scalePow, (polyTrim_eq_nil_iff P).mp hnil k, Int.zero_mul]; rfl
    have hP0 : PolyEq P [] := fun k => (polyTrim_eq_nil_iff P).mp hnil k
    rw [polyDeg_eq_of_PolyEq h0, polyDeg_eq_of_PolyEq hP0]
  · let d := polyDeg P
    have htop : polyCoeff (polyScalePow α P) d ≠ 0 := by
      rw [polyCoeff_scalePow, polyCoeff_deg_eq_lead P hnil]
      exact Int.mul_ne_zero (polyLead_ne_zero hnil) (intPow_ne_zero hα d)
    have hgt : ∀ k : Nat, d < k → polyCoeff (polyScalePow α P) k = 0 := by
      intro k hk; rw [polyCoeff_scalePow, polyCoeff_gt_deg P k hk, Int.zero_mul]
    exact (polyDeg_eq_of_lead htop hgt).1

theorem irreducible_scalePow_iff {α : Int} (hα : α ≠ 0) (P : IntPoly) :
    IsIrreducibleQPoly (polyScalePow α P) ↔ IsIrreducibleQPoly P := by
  constructor
  · intro hirr
    refine ⟨by rw [← polyDeg_scalePow hα P]; exact hirr.1, ?_⟩
    intro m A B hm hdA hdB heq
    apply hirr.2 m (polyScalePow α A) (polyScalePow α B) hm
    · rw [polyDeg_scalePow hα A]; exact hdA
    · rw [polyDeg_scalePow hα B]; exact hdB
    · have hsc : PolyEq (polyScale (Int.ofNat m) (polyScalePow α P))
          (polyScalePow α (polyScale (Int.ofNat m) P)) := by
        intro k; rw [polyCoeff_scale, polyCoeff_scalePow, polyCoeff_scalePow, polyCoeff_scale]; grind
      apply PolyEq.trans hsc
      apply PolyEq.trans (PolyEq.symm (polyComp_monom_linear_eq_scalePow α _))
      apply PolyEq.trans (polyComp_congr_left [0, α] heq)
      apply PolyEq.trans (polyComp_mul A B [0, α])
      exact PolyEq.trans
        (PolyEq.mul_left _ (polyComp_monom_linear_eq_scalePow α A))
        (PolyEq.mul_right _ (polyComp_monom_linear_eq_scalePow α B))
  · intro hirr
    refine ⟨by rw [polyDeg_scalePow hα P]; exact hirr.1, ?_⟩
    intro m A B hm hdA hdB heq
    have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
    have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
    let dA := polyDeg A
    let dB := polyDeg B
    have hd_sum : polyDeg P = dA + dB := by
      have hm_deg := (polyDeg_mul hAne hBne).2.1
      have hs_ne : polyTrim (polyScalePow α P) ≠ [] := by
        intro h; have := hirr.1; rw [← polyDeg_scalePow hα P] at this; simp [polyDeg, h] at this
      have hs_deg := (polyDeg_scale_nonzero (c := Int.ofNat m) (int_ofNat_ne_zero hm) hs_ne).2.1
      rw [← polyDeg_eq_of_PolyEq heq, hs_deg, polyDeg_scalePow hα P] at hm_deg
      exact hm_deg
    have hcs_lhs : PolyEq (polyCounterScale α (dA + dB) (polyScale (Int.ofNat m) (polyScalePow α P)))
        (polyScale (Int.ofNat m) (polyScale (intPow α (dA + dB)) P)) := by
      have h1 : PolyEq (polyCounterScale α (dA + dB) (polyScale (Int.ofNat m) (polyScalePow α P)))
          (polyScale (Int.ofNat m) (polyCounterScale α (dA + dB) (polyScalePow α P))) := by
        intro k
        rw [polyCoeff_scale (Int.ofNat m) (polyCounterScale α (dA + dB) (polyScalePow α P)) k,
            polyCoeff_counterScale, polyCoeff_counterScale]
        by_cases hle : k ≤ dA + dB
        · simp only [hle, ↓reduceIte, polyCoeff_scale]; grind
        · simp only [hle, ↓reduceIte, Int.mul_zero]
      exact PolyEq.trans h1 (PolyEq.scale_congr (Int.ofNat m)
        (polyCounterScale_scalePow α (by omega : polyDeg P ≤ dA + dB)))
    have hcs_congr : PolyEq (polyCounterScale α (dA + dB) (polyScale (Int.ofNat m) (polyScalePow α P)))
        (polyCounterScale α (dA + dB) (polyMul A B)) := by
      intro k
      rw [polyCoeff_counterScale, polyCoeff_counterScale, heq k]
    have hprod_eq := PolyEq.trans (PolyEq.symm hcs_lhs)
      (PolyEq.trans hcs_congr (polyCounterScale_mul α hAne hBne))
    have hirr_scaled : IsIrreducibleQPoly (polyScale (intPow α (dA + dB)) P) :=
      (irreducible_scale_iff (intPow_ne_zero hα (dA + dB)) P).mpr hirr
    exact hirr_scaled.2 m (polyCounterScale α dA A) (polyCounterScale α dB B) hm
      (by rw [polyDeg_counterScale hα hAne]; exact hdA)
      (by rw [polyDeg_counterScale hα hBne]; exact hdB)
      hprod_eq

theorem polyComp_shift_inv (β : Int) (P : IntPoly) :
    PolyEq (polyComp (polyComp P [β, 1]) [-β, 1]) P := by
  apply PolyEq.trans (polyComp_comp P [β, 1] [-β, 1])
  have hlin : PolyEq (polyComp [β, 1] [-β, 1]) [0, 1] := by
    intro k
    change polyCoeff (polyAdd [β] (polyMul [-β, 1] (polyAdd [1] (polyMul [-β, 1] [])))) k =
           polyCoeff [0, 1] k
    rw [polyCoeff_add, PolyEq.mul_right [-β, 1]
          (PolyEq.add_congr (PolyEq.refl [1]) (polyMul_nil_right [-β, 1])) k]
    have h1 : PolyEq (polyMul [-β, 1] (polyAdd [1] [])) [-β, 1] := by
      intro idx
      cases idx with
      | zero => simp [polyAdd, polyMul, polyScale]
      | succ j1 =>
        cases j1 with
        | zero => simp [polyAdd, polyMul, polyScale]
        | succ j2 => simp [polyAdd, polyMul, polyScale]
    rw [h1 k]
    cases k with
    | zero => simp; omega
    | succ j1 =>
      cases j1 <;> simp
  exact PolyEq.trans (polyComp_congr_right P hlin) (polyComp_X P)

theorem polyDeg_comp_shift (β : Int) (P : IntPoly) :
    polyDeg (polyComp P [β, 1]) = polyDeg P := by
  have hle : ∀ (γ : Int) (Q : IntPoly), polyDeg (polyComp Q [γ, 1]) ≤ polyDeg Q := by
    intro γ Q
    -- Prove by induction on list Q that polyDeg (comp Q [γ, 1]) <= Q.length - 1, applied to polyTrim Q!
    have hlist : ∀ L : IntPoly, ∀ k : Nat, L.length ≤ k → polyCoeff (polyComp L [γ, 1]) k = 0 := by
      intro L
      induction L with
      | nil => intro k _; rfl
      | cons c cs ih =>
        intro k hk
        simp only [List.length_cons] at hk
        rw [polyComp_cons, polyCoeff_add]
        have hc0 : polyCoeff [c] k = 0 := by
          have hk1 : 1 ≤ k := by omega
          cases k with | zero => omega | succ _ => rfl
        rw [hc0, Int.zero_add, polyMul_cons, polyCoeff_add, polyCoeff_scale]
        have h1 : polyCoeff (polyComp cs [γ, 1]) k = 0 := ih k (by omega)
        rw [h1, Int.mul_zero, Int.zero_add]
        cases k with
        | zero => omega
        | succ j =>
          simp only [polyCoeff_cons_succ]
          rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.one_mul, ih j (by omega), Int.zero_add]
          cases j <;> rfl
    have htr := polyComp_congr_left [γ, 1] (fun k => polyCoeff_trim Q k)
    rw [← polyDeg_eq_of_PolyEq htr]
    apply polyDeg_le_of_gt_zero
    intro k hk
    unfold polyDeg at hk
    apply hlist (polyTrim Q) k
    cases h : polyTrim Q with
    | nil => simp
    | cons _ _ => rw [h] at hk; simp only [List.length_cons, Nat.add_sub_cancel] at hk ⊢; omega
  have h1 := hle β P
  have h2 := hle (-β) (polyComp P [β, 1])
  rw [polyDeg_eq_of_PolyEq (polyComp_shift_inv β P)] at h2
  omega

theorem irreducible_comp_shift_iff (β : Int) (P : IntPoly) :
    IsIrreducibleQPoly (polyComp P [β, 1]) ↔ IsIrreducibleQPoly P := by
  have hfwd : ∀ (γ : Int) (Q : IntPoly),
      IsIrreducibleQPoly Q → IsIrreducibleQPoly (polyComp Q [γ, 1]) := by
    intro γ Q hirr
    refine ⟨by rw [polyDeg_comp_shift]; exact hirr.1, ?_⟩
    intro m A B hm hdA hdB heq
    apply hirr.2 m (polyComp A [-γ, 1]) (polyComp B [-γ, 1]) hm
    · rw [polyDeg_comp_shift]; exact hdA
    · rw [polyDeg_comp_shift]; exact hdB
    · have h1 := polyComp_congr_left [-γ, 1] heq
      have hlhs : PolyEq (polyComp (polyScale (Int.ofNat m) (polyComp Q [γ, 1])) [-γ, 1])
          (polyScale (Int.ofNat m) Q) :=
        PolyEq.trans (polyComp_scale (Int.ofNat m) _ [-γ, 1])
          (PolyEq.scale_congr (Int.ofNat m) (polyComp_shift_inv γ Q))
      exact PolyEq.trans (PolyEq.symm hlhs) (PolyEq.trans h1 (polyComp_mul A B [-γ, 1]))
  constructor
  · intro h
    exact (irreducible_polyEq_iff (polyComp_shift_inv β P)).mp (hfwd (-β) _ h)
  · exact hfwd β P

/-- **Full Bidirectional Linear Substitution Theorem**:
    For every `α ≠ 0` and `β ∈ ℤ`, `P(α X + β)` is `ℚ`-irreducible iff `P(X)` is `ℚ`-irreducible. -/
theorem irreducible_comp_linear_iff {α : Int} (hα : α ≠ 0) (β : Int) (P : IntPoly) :
    IsIrreducibleQPoly (polyComp P [β, α]) ↔ IsIrreducibleQPoly P := by
  have hdecomp : PolyEq (polyComp P [β, α]) (polyComp (polyComp P [β, 1]) [0, α]) := by
    apply PolyEq.symm
    apply PolyEq.trans (polyComp_comp P [β, 1] [0, α])
    apply polyComp_congr_right P
    intro k
    cases k with
    | zero => simp [polyComp, polyAdd, polyMul, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyComp, polyAdd, polyMul, polyScale]
      | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
  rw [irreducible_polyEq_iff hdecomp,
      irreducible_polyEq_iff (polyComp_monom_linear_eq_scalePow α _),
      irreducible_scalePow_iff hα,
      irreducible_comp_shift_iff β P]

end FermatPoly
