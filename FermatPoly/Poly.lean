module

@[expose] public section

/-!
# Integer Polynomial Algebra & Homogenized Affine Substitutions (`FermatPoly/Poly.lean`)

Self-contained polynomial algebra over `Int` (`IntPoly := List Int`) in pure Lean 4 `Init`:
- Coefficient access, degree, trimming, leading coefficient, and semantic equality (`PolyEq`);
- Ring operations (`polyAdd`, `polyNeg`, `polySub`, `polyScale`, `polyMul`, `polyPow`, `polyComp`);
- Even/conjugate operations (`polyNegVar`, `polySpreadEven`, `polyExtractEven`);
- Homogenized affine transformation `polyHomAffine α β γ N P = ∑_{k=0}^N P_k γ^(N-k) (α X + β)^k`
  and integer polynomial evaluation `polyEvalInt`.
-/

namespace FermatPoly

macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction (fun $h => ?_))

abbrev IntPoly := List Int

def polyCoeff : IntPoly → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

@[simp] theorem polyCoeff_nil (k : Nat) : polyCoeff [] k = 0 := rfl
@[simp] theorem polyCoeff_cons_zero (c : Int) (cs : IntPoly) : polyCoeff (c :: cs) 0 = c := rfl
@[simp] theorem polyCoeff_cons_succ (c : Int) (cs : IntPoly) (k : Nat) :
    polyCoeff (c :: cs) (k + 1) = polyCoeff cs k := rfl

def PolyEq (P Q : IntPoly) : Prop :=
  ∀ k : Nat, polyCoeff P k = polyCoeff Q k

theorem PolyEq.refl (P : IntPoly) : PolyEq P P := fun _ => rfl
theorem PolyEq.symm {P Q : IntPoly} (h : PolyEq P Q) : PolyEq Q P := fun k => (h k).symm
theorem PolyEq.trans {P Q R : IntPoly} (h1 : PolyEq P Q) (h2 : PolyEq Q R) : PolyEq P R :=
  fun k => (h1 k).trans (h2 k)

def polyTrim : IntPoly → IntPoly
  | [] => []
  | c :: cs =>
    match polyTrim cs with
    | [] => if c == 0 then [] else [c]
    | ts => c :: ts

theorem polyCoeff_trim (P : IntPoly) : ∀ k : Nat, polyCoeff (polyTrim P) k = polyCoeff P k := by
  induction P with
  | nil => intro k; rfl
  | cons c cs ih =>
    intro k
    unfold polyTrim
    generalize ht : polyTrim cs = ts
    rw [ht] at ih
    cases ts with
    | nil =>
      by_cases hc : (c == 0) = true
      · have hc0 : c = 0 := eq_of_beq hc
        simp only [hc, ↓reduceIte]
        cases k with
        | zero => simp [hc0]
        | succ k' =>
          have h0 := ih k'
          simp only [polyCoeff_nil] at h0 ⊢
          simp only [polyCoeff_cons_succ]
          exact h0
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k' =>
          have h0 := ih k'
          simp only [polyCoeff_nil] at h0
          simp only [polyCoeff_cons_succ, polyCoeff_nil]
          exact h0
    | cons t ts' =>
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

def listLastZero : IntPoly → Int
  | [] => 0
  | [x] => x
  | _ :: y :: ys => listLastZero (y :: ys)

theorem listLastZero_cons_ne_nil (a : Int) : ∀ (L : IntPoly), L ≠ [] →
    listLastZero (a :: L) = listLastZero L
  | [], h => False.elim (h rfl)
  | _ :: _, _ => rfl

theorem polyCoeff_len_sub_one : ∀ (L : IntPoly), L ≠ [] →
    polyCoeff L (L.length - 1) = listLastZero L
  | [], h => False.elim (h rfl)
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact polyCoeff_len_sub_one (y :: ys) (List.cons_ne_nil y ys)

theorem polyTrim_last_nonzero : ∀ P : IntPoly,
    polyTrim P ≠ [] → listLastZero (polyTrim P) ≠ 0 := by
  intro P
  induction P with
  | nil => intro h; exact False.elim (h rfl)
  | cons c cs ih =>
    unfold polyTrim
    cases ht : polyTrim cs with
    | nil =>
      by_cases hc : (c == 0) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        intro _ h0
        exact hc (beq_iff_eq.mpr h0)
    | cons t ts' =>
      intro _
      rw [listLastZero_cons_ne_nil c (t :: ts') (List.cons_ne_nil t ts')]
      rw [ht] at ih
      exact ih (List.cons_ne_nil t ts')

theorem polyTrim_eq_nil_iff (P : IntPoly) : polyTrim P = [] ↔ ∀ k : Nat, polyCoeff P k = 0 := by
  constructor
  · intro h k
    rw [← polyCoeff_trim P k, h]
    rfl
  · induction P with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro hall
      have hc0 : c = 0 := hall 0
      have hcs : ∀ k, polyCoeff cs k = 0 := fun k => hall (k + 1)
      have htrim := ih hcs
      simp [polyTrim, htrim, hc0]

theorem polyTrim_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) : polyTrim P = polyTrim Q := by
  have h' : ∀ k, polyCoeff (polyTrim P) k = polyCoeff (polyTrim Q) k := by
    intro k; rw [polyCoeff_trim, polyCoeff_trim]; exact h k
  have hlastP : polyTrim P ≠ [] → listLastZero (polyTrim P) ≠ 0 := polyTrim_last_nonzero P
  have hlastQ : polyTrim Q ≠ [] → listLastZero (polyTrim Q) ≠ 0 := polyTrim_last_nonzero Q
  generalize polyTrim P = A at h' hlastP
  generalize polyTrim Q = B at h' hlastQ
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      exfalso
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hc := h' ((b :: bs).length - 1)
      rw [polyCoeff_nil, polyCoeff_len_sub_one (b :: bs) hne] at hc
      exact hlastQ hne hc.symm
  | cons a as iha =>
    cases B with
    | nil =>
      exfalso
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      have hc := h' ((a :: as).length - 1)
      rw [polyCoeff_nil, polyCoeff_len_sub_one (a :: as) hne] at hc
      exact hlastP hne hc
    | cons b bs =>
      have hab : a = b := h' 0
      subst hab
      congr 1
      apply iha
      · intro hne
        have h1 := hlastP (List.cons_ne_nil a as)
        rwa [listLastZero_cons_ne_nil a as hne] at h1
      · intro k; exact h' (k + 1)
      · intro hne
        have h1 := hlastQ (List.cons_ne_nil a bs)
        rwa [listLastZero_cons_ne_nil a bs hne] at h1

def polyDeg (P : IntPoly) : Nat :=
  (polyTrim P).length - 1

def polyLead (P : IntPoly) : Int :=
  listLastZero (polyTrim P)

theorem polyCoeff_eq_zero_of_gt_length : ∀ (P : IntPoly) (k : Nat),
    P.length ≤ k → polyCoeff P k = 0
  | [], _, _ => rfl
  | _ :: cs, k + 1, h => polyCoeff_eq_zero_of_gt_length cs k (Nat.le_of_succ_le_succ h)

theorem polyCoeff_gt_deg (P : IntPoly) (k : Nat) (hk : polyDeg P < k) : polyCoeff P k = 0 := by
  rw [← polyCoeff_trim P k]
  unfold polyDeg at hk
  cases ht : polyTrim P with
  | nil => rfl
  | cons c cs =>
    rw [ht] at hk
    simp only [List.length_cons, Nat.add_sub_cancel] at hk
    apply polyCoeff_eq_zero_of_gt_length (c :: cs) k
    simp only [List.length_cons]
    omega

theorem polyCoeff_deg_eq_lead (P : IntPoly) (hne : polyTrim P ≠ []) :
    polyCoeff P (polyDeg P) = polyLead P := by
  rw [← polyCoeff_trim P (polyDeg P)]
  unfold polyDeg polyLead
  exact polyCoeff_len_sub_one (polyTrim P) hne

theorem polyLead_ne_zero {P : IntPoly} (hne : polyTrim P ≠ []) : polyLead P ≠ 0 :=
  polyTrim_last_nonzero P hne

theorem polyTrim_ne_nil_of_coeff_ne_zero {P : IntPoly} {k : Nat}
    (h : polyCoeff P k ≠ 0) : polyTrim P ≠ [] := by
  intro hnil
  exact h ((polyTrim_eq_nil_iff P).mp hnil k)

theorem polyDeg_le_of_gt_zero {P : IntPoly} {d : Nat}
    (h : ∀ k : Nat, d < k → polyCoeff P k = 0) : polyDeg P ≤ d := by
  by_cases hnil : polyTrim P = []
  · simp [polyDeg, hnil]
  · by_contra hgt
    have hlt : d < polyDeg P := by omega
    have hlead := polyCoeff_deg_eq_lead P hnil
    rw [h (polyDeg P) hlt] at hlead
    exact polyLead_ne_zero hnil hlead.symm

theorem polyDeg_eq_of_lead {P : IntPoly} {d : Nat}
    (hd : polyCoeff P d ≠ 0) (hgt : ∀ k : Nat, d < k → polyCoeff P k = 0) :
    polyDeg P = d ∧ polyLead P = polyCoeff P d := by
  have hne := polyTrim_ne_nil_of_coeff_ne_zero hd
  have hle : polyDeg P ≤ d := polyDeg_le_of_gt_zero hgt
  have hge : d ≤ polyDeg P := by
    by_contra hlt
    exact hd (polyCoeff_gt_deg P d (by omega))
  have heq : polyDeg P = d := by omega
  refine ⟨heq, ?_⟩
  rw [← polyCoeff_deg_eq_lead P hne, heq]

theorem polyDeg_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) : polyDeg P = polyDeg Q := by
  unfold polyDeg; rw [polyTrim_eq_of_PolyEq h]

theorem polyLead_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) : polyLead P = polyLead Q := by
  unfold polyLead; rw [polyTrim_eq_of_PolyEq h]

/-! ### Polynomial Ring Operations -/

def polyAdd : IntPoly → IntPoly → IntPoly
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polyNeg : IntPoly → IntPoly
  | [] => []
  | p :: ps => (-p) :: polyNeg ps

def polySub (P Q : IntPoly) : IntPoly :=
  polyAdd P (polyNeg Q)

def polyScale (a : Int) : IntPoly → IntPoly
  | [] => []
  | p :: ps => (a * p) :: polyScale a ps

def polyMul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | p :: ps, qs => polyAdd (polyScale p qs) (0 :: polyMul ps qs)

def polyPow (P : IntPoly) : Nat → IntPoly
  | 0 => [1]
  | n + 1 => polyMul P (polyPow P n)

def polyComp : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | c :: cs, Q => polyAdd [c] (polyMul Q (polyComp cs Q))

def natPow (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * natPow b n

def intPow (z : Int) : Nat → Int
  | 0 => 1
  | n + 1 => z * intPow z n

@[simp] theorem natPow_zero (b : Nat) : natPow b 0 = 1 := rfl
@[simp] theorem natPow_succ (b n : Nat) : natPow b (n + 1) = b * natPow b n := rfl
@[simp] theorem intPow_zero (z : Int) : intPow z 0 = 1 := rfl
@[simp] theorem intPow_succ (z : Int) (n : Nat) : intPow z (n + 1) = z * intPow z n := rfl

theorem intPow_ofNat (b n : Nat) : intPow (Int.ofNat b) n = Int.ofNat (natPow b n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intPow_succ, natPow_succ, ih]
    rfl

theorem intPow_mul (a b : Int) : ∀ n : Nat, intPow (a * b) n = intPow a n * intPow b n
  | 0 => rfl
  | n + 1 => by
    simp only [intPow_succ, intPow_mul a b n]
    grind

theorem intPow_add (a : Int) : ∀ m n : Nat, intPow a (m + n) = intPow a m * intPow a n
  | 0, _ => by simp [intPow]
  | m + 1, n => by
    rw [Nat.succ_add, intPow_succ, intPow_succ, intPow_add a m n]
    grind

theorem intPow_pos {z : Int} (hz : 0 < z) : ∀ n : Nat, 0 < intPow z n
  | 0 => by simp [intPow]
  | n + 1 => Int.mul_pos hz (intPow_pos hz n)

theorem intPow_ne_zero {z : Int} (hz : z ≠ 0) : ∀ n : Nat, intPow z n ≠ 0
  | 0 => by simp [intPow]
  | n + 1 => Int.mul_ne_zero hz (intPow_ne_zero hz n)

theorem intPow_neg_one_even : ∀ k : Nat, intPow (-1) (2 * k) = 1
  | 0 => rfl
  | k + 1 => by
    have h : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [h, intPow_add, intPow_neg_one_even k]
    rfl

theorem intPow_neg_one_odd : ∀ k : Nat, intPow (-1) (2 * k + 1) = -1
  | 0 => rfl
  | k + 1 => by
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h, intPow_add, intPow_neg_one_odd k]
    rfl

theorem intPow_neg (z : Int) (n : Nat) : intPow (-z) n = intPow (-1) n * intPow z n := by
  have h : -z = (-1 : Int) * z := by omega
  rw [h, intPow_mul]

@[simp] theorem polyCoeff_singleton (c : Int) (k : Nat) :
    polyCoeff [c] k = if k = 0 then c else 0 := by
  cases k <;> rfl

@[simp] theorem polyCoeff_add (P Q : IntPoly) (k : Nat) :
    polyCoeff (polyAdd P Q) k = polyCoeff P k + polyCoeff Q k := by
  induction P generalizing Q k with
  | nil => simp [polyAdd]
  | cons p ps ih =>
    cases Q with
    | nil => simp [polyAdd]
    | cons q qs =>
      cases k with
      | zero => simp [polyAdd]
      | succ k' => simp [polyAdd, ih]

@[simp] theorem polyCoeff_neg (P : IntPoly) (k : Nat) :
    polyCoeff (polyNeg P) k = - polyCoeff P k := by
  induction P generalizing k with
  | nil => simp [polyNeg]
  | cons p ps ih =>
    cases k <;> simp [polyNeg, ih]

@[simp] theorem polyCoeff_sub (P Q : IntPoly) (k : Nat) :
    polyCoeff (polySub P Q) k = polyCoeff P k - polyCoeff Q k := by
  unfold polySub
  rw [polyCoeff_add, polyCoeff_neg]
  omega

@[simp] theorem polyCoeff_scale (a : Int) (P : IntPoly) (k : Nat) :
    polyCoeff (polyScale a P) k = a * polyCoeff P k := by
  induction P generalizing k with
  | nil => simp [polyScale]
  | cons p ps ih =>
    cases k <;> simp [polyScale, ih]

def finSumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => finSumInt m f + f m

theorem finSumInt_zero_fn (n : Nat) : finSumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSumInt, ih]

theorem finSumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSumInt
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem finSumInt_add (n : Nat) (f g : Nat → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSumInt
    rw [ih]
    omega

theorem finSumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSumInt n (fun i => c * f i) = c * finSumInt n f := by
  induction n with
  | zero => simp [finSumInt]
  | succ m ih =>
    unfold finSumInt
    rw [ih, Int.mul_add]

theorem finSumInt_succ_first (n : Nat) (f : Nat → Int) :
    finSumInt (n + 1) f = f 0 + finSumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finSumInt]
  | succ m ih =>
    change finSumInt (m + 1) f + f (m + 1) = f 0 + (finSumInt m (fun i => f (i + 1)) + f (m + 1))
    rw [ih]
    omega

theorem finSumInt_eq_single {n : Nat} (i0 : Nat) (hi0 : i0 < n) (f : Nat → Int)
    (hzero : ∀ i, i < n → i ≠ i0 → f i = 0) :
    finSumInt n f = f i0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold finSumInt
    by_cases heq : i0 = m
    · rw [heq]
      have h0 : finSumInt m f = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero_fn m
        · intro i hi; exact hzero i (Nat.lt_succ_of_lt hi) (by omega)
      rw [h0, Int.zero_add]
    · have hlt : i0 < m := by omega
      rw [ih hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
          hzero m (Nat.lt_succ_self m) (Ne.symm heq), Int.add_zero]

theorem finSumInt_dvd {n : Nat} {d : Int} {f : Nat → Int}
    (h : ∀ i, i < n → d ∣ f i) : d ∣ finSumInt n f := by
  induction n with
  | zero => exact ⟨0, by simp [finSumInt]⟩
  | succ m ih =>
    unfold finSumInt
    obtain ⟨u, hu⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨v, hv⟩ := h m (Nat.lt_succ_self m)
    exact ⟨u + v, by rw [hu, hv, Int.mul_add]⟩

theorem polyCoeff_mul (P Q : IntPoly) (k : Nat) :
    polyCoeff (polyMul P Q) k =
      finSumInt (k + 1) (fun i => polyCoeff P i * polyCoeff Q (k - i)) := by
  induction P generalizing k with
  | nil =>
    simp only [polyMul, polyCoeff_nil, Int.zero_mul]
    exact (finSumInt_zero_fn (k + 1)).symm
  | cons p ps ih =>
    unfold polyMul
    rw [polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      simp [finSumInt]
    | succ k' =>
      simp only [polyCoeff_cons_succ]
      rw [ih k', finSumInt_succ_first (k' + 1)]
      simp only [polyCoeff_cons_zero, Nat.sub_zero]
      congr 1
      apply finSumInt_congr
      intro i _
      simp only [polyCoeff_cons_succ, Nat.succ_sub_succ_eq_sub]

theorem polyMul_cons (p : Int) (ps qs : IntPoly) :
    polyMul (p :: ps) qs = polyAdd (polyScale p qs) (0 :: polyMul ps qs) := rfl

theorem polyComp_cons (c : Int) (cs Q : IntPoly) :
    polyComp (c :: cs) Q = polyAdd [c] (polyMul Q (polyComp cs Q)) := rfl

theorem polyMul_const_left (c : Int) (Q : IntPoly) :
    PolyEq (polyMul [c] Q) (polyScale c Q) := by
  intro k
  rw [polyMul_cons, polyCoeff_add, polyCoeff_scale]
  have hz : polyCoeff (0 :: polyMul [] Q) k = 0 := by cases k <;> rfl
  rw [hz, Int.add_zero]

theorem polyMul_nil_right (P : IntPoly) : PolyEq (polyMul P []) [] := by
  intro k
  rw [polyCoeff_mul]
  simp only [polyCoeff_nil, Int.mul_zero]
  exact finSumInt_zero_fn (k + 1)

theorem finSumInt_succ (m : Nat) (f : Nat → Int) :
    finSumInt (m + 1) f = finSumInt m f + f m := rfl

theorem polyMul_comm (P Q : IntPoly) : PolyEq (polyMul P Q) (polyMul Q P) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  have hrev : ∀ (n : Nat) (f : Nat → Int),
      finSumInt n f = finSumInt n (fun i => f (n - 1 - i)) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro f
      rw [finSumInt_succ_first, finSumInt_succ]
      simp only [Nat.succ_sub_one, Nat.sub_self]
      rw [Int.add_comm (f 0), ih (fun i => f (i + 1))]
      congr 1
      apply finSumInt_congr
      intro i hi
      have hidx : m - 1 - i + 1 = m - i := by omega
      rw [hidx]
  rw [hrev (k + 1)]
  apply finSumInt_congr
  intro i hi
  simp only [Nat.add_sub_cancel]
  have hsub : k - (k - i) = i := by omega
  rw [hsub, Int.mul_comm]

theorem polyAdd_comm (P Q : IntPoly) : PolyEq (polyAdd P Q) (polyAdd Q P) := by
  intro k; rw [polyCoeff_add, polyCoeff_add, Int.add_comm]

theorem polyAdd_assoc (P Q R : IntPoly) :
    PolyEq (polyAdd (polyAdd P Q) R) (polyAdd P (polyAdd Q R)) := by
  intro k; simp [Int.add_assoc]

theorem polyMul_add (P Q R : IntPoly) :
    PolyEq (polyMul P (polyAdd Q R)) (polyAdd (polyMul P Q) (polyMul P R)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← finSumInt_add]
  apply finSumInt_congr
  intro i _
  rw [polyCoeff_add, Int.mul_add]

theorem polyAdd_mul (P Q R : IntPoly) :
    PolyEq (polyMul (polyAdd P Q) R) (polyAdd (polyMul P R) (polyMul Q R)) := by
  intro k
  rw [polyMul_comm (polyAdd P Q) R k, polyMul_add R P Q k, polyCoeff_add,
      polyMul_comm R P k, polyMul_comm R Q k, ← polyCoeff_add]

theorem polyScale_mul (c : Int) (P Q : IntPoly) :
    PolyEq (polyMul (polyScale c P) Q) (polyScale c (polyMul P Q)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_scale, polyCoeff_mul, ← finSumInt_mul_left]
  apply finSumInt_congr
  intro i _
  rw [polyCoeff_scale, Int.mul_assoc]

theorem polyMul_scale (P : IntPoly) (c : Int) (Q : IntPoly) :
    PolyEq (polyMul P (polyScale c Q)) (polyScale c (polyMul P Q)) := by
  intro k
  rw [polyMul_comm P (polyScale c Q) k, polyScale_mul c Q P k,
      polyCoeff_scale, polyMul_comm Q P k, ← polyCoeff_scale]

theorem PolyEq.mul_left {P1 P2 : IntPoly} (Q : IntPoly) (h : PolyEq P1 P2) :
    PolyEq (polyMul P1 Q) (polyMul P2 Q) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  apply finSumInt_congr
  intro i _; rw [h i]

theorem PolyEq.mul_right (P : IntPoly) {Q1 Q2 : IntPoly} (h : PolyEq Q1 Q2) :
    PolyEq (polyMul P Q1) (polyMul P Q2) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  apply finSumInt_congr
  intro i _; rw [h (k - i)]

theorem PolyEq.add_congr {A1 A2 B1 B2 : IntPoly} (h1 : PolyEq A1 A2) (h2 : PolyEq B1 B2) :
    PolyEq (polyAdd A1 B1) (polyAdd A2 B2) := by
  intro k; rw [polyCoeff_add, polyCoeff_add, h1 k, h2 k]

theorem PolyEq.scale_congr (c : Int) {A B : IntPoly} (h : PolyEq A B) :
    PolyEq (polyScale c A) (polyScale c B) := by
  intro k; rw [polyCoeff_scale, polyCoeff_scale, h k]

theorem polyMul_zero_cons (P Q : IntPoly) :
    PolyEq (polyMul (0 :: P) Q) (0 :: polyMul P Q) := by
  intro k
  rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]

theorem polyMul_assoc (P Q R : IntPoly) :
    PolyEq (polyMul (polyMul P Q) R) (polyMul P (polyMul Q R)) := by
  induction P with
  | nil => intro k; rfl
  | cons p ps ih =>
    intro k
    rw [polyMul_cons, polyMul_cons]
    have h1 := polyAdd_mul (polyScale p Q) (0 :: polyMul ps Q) R k
    rw [h1, polyCoeff_add, polyCoeff_add]
    have hleft : polyCoeff (polyMul (polyScale p Q) R) k =
        polyCoeff (polyScale p (polyMul Q R)) k := polyScale_mul p Q R k
    have hright : polyCoeff (polyMul (0 :: polyMul ps Q) R) k =
        polyCoeff (0 :: polyMul ps (polyMul Q R)) k := by
      rw [polyMul_zero_cons]
      cases k with
      | zero => rfl
      | succ k' => simp [ih k']
    rw [hleft, hright]

theorem polyDeg_mul {A B : IntPoly} (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ []) :
    polyTrim (polyMul A B) ≠ [] ∧
    polyDeg (polyMul A B) = polyDeg A + polyDeg B ∧
    polyLead (polyMul A B) = polyLead A * polyLead B := by
  let dA := polyDeg A
  let dB := polyDeg B
  have htop : polyCoeff (polyMul A B) (dA + dB) = polyLead A * polyLead B := by
    rw [polyCoeff_mul]
    rw [finSumInt_eq_single dA (by omega)]
    · simp only [Nat.add_sub_cancel_left]
      rw [polyCoeff_deg_eq_lead A hA, polyCoeff_deg_eq_lead B hB]
    · intro i hi hne
      by_cases h1 : dA < i
      · rw [polyCoeff_gt_deg A i h1, Int.zero_mul]
      · have h2 : dB < dA + dB - i := by omega
        rw [polyCoeff_gt_deg B (dA + dB - i) h2, Int.mul_zero]
  have htop_ne : polyCoeff (polyMul A B) (dA + dB) ≠ 0 := by
    rw [htop]
    exact Int.mul_ne_zero (polyLead_ne_zero hA) (polyLead_ne_zero hB)
  have hgt : ∀ k : Nat, dA + dB < k → polyCoeff (polyMul A B) k = 0 := by
    intro k hk
    rw [polyCoeff_mul]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (k + 1)
    · intro i _
      by_cases h1 : dA < i
      · rw [polyCoeff_gt_deg A i h1, Int.zero_mul]
      · have h2 : dB < k - i := by omega
        rw [polyCoeff_gt_deg B (k - i) h2, Int.mul_zero]
  obtain ⟨hdeg, hlead⟩ := polyDeg_eq_of_lead htop_ne hgt
  exact ⟨polyTrim_ne_nil_of_coeff_ne_zero htop_ne, hdeg, hlead.trans htop⟩

theorem polyDeg_scale_nonzero {c : Int} {P : IntPoly} (hc : c ≠ 0) (hP : polyTrim P ≠ []) :
    polyTrim (polyScale c P) ≠ [] ∧
    polyDeg (polyScale c P) = polyDeg P ∧
    polyLead (polyScale c P) = c * polyLead P := by
  let d := polyDeg P
  have htop : polyCoeff (polyScale c P) d = c * polyLead P := by
    rw [polyCoeff_scale, polyCoeff_deg_eq_lead P hP]
  have htop_ne : polyCoeff (polyScale c P) d ≠ 0 := by
    rw [htop]; exact Int.mul_ne_zero hc (polyLead_ne_zero hP)
  have hgt : ∀ k : Nat, d < k → polyCoeff (polyScale c P) k = 0 := by
    intro k hk; rw [polyCoeff_scale, polyCoeff_gt_deg P k hk, Int.mul_zero]
  obtain ⟨hdeg, hlead⟩ := polyDeg_eq_of_lead htop_ne hgt
  exact ⟨polyTrim_ne_nil_of_coeff_ne_zero htop_ne, hdeg, hlead.trans htop⟩

/-! ### Composition Laws (`polyComp`) -/

theorem polyComp_congr_left {A1 A2 : IntPoly} (Q : IntPoly) (heq : PolyEq A1 A2) :
    PolyEq (polyComp A1 Q) (polyComp A2 Q) := by
  have htrim : ∀ L : IntPoly, PolyEq (polyComp (polyTrim L) Q) (polyComp L Q) := by
    intro L
    induction L with
    | nil => exact PolyEq.refl _
    | cons x xs ihL =>
      unfold polyTrim
      generalize ht : polyTrim xs = ts
      rw [ht] at ihL
      cases ts with
      | nil =>
        have h0 : PolyEq (polyComp xs Q) [] := PolyEq.symm ihL
        by_cases hx : (x == 0) = true
        · have hx0 : x = 0 := eq_of_beq hx
          simp only [hx, ↓reduceIte]
          intro idx
          rw [polyComp_cons, polyCoeff_add, PolyEq.mul_right Q h0 idx, polyMul_nil_right Q idx, hx0]
          cases idx <;> rfl
        · simp only [hx, Bool.false_eq_true, ↓reduceIte]
          intro idx
          rw [polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add,
              PolyEq.mul_right Q h0 idx, show polyComp [] Q = [] from rfl, polyMul_nil_right Q idx]
      | cons t ts' =>
        rw [polyComp_cons, polyComp_cons]
        exact PolyEq.add_congr (PolyEq.refl _) (PolyEq.mul_right Q ihL)
  intro m
  rw [← htrim A1 m, ← htrim A2 m, polyTrim_eq_of_PolyEq heq]

theorem polyComp_congr_right (P : IntPoly) {Q1 Q2 : IntPoly} (heq : PolyEq Q1 Q2) :
    PolyEq (polyComp P Q1) (polyComp P Q2) := by
  induction P with
  | nil => exact PolyEq.refl _
  | cons c cs ih =>
    rw [polyComp_cons, polyComp_cons]
    apply PolyEq.add_congr (PolyEq.refl _)
    exact PolyEq.trans (PolyEq.mul_left _ heq) (PolyEq.mul_right Q2 ih)

theorem polyComp_add (A B Q : IntPoly) :
    PolyEq (polyComp (polyAdd A B) Q) (polyAdd (polyComp A Q) (polyComp B Q)) := by
  induction A generalizing B with
  | nil => intro m; simp [polyAdd, polyComp]
  | cons a as iha =>
    cases B with
    | nil => intro m; simp [polyAdd, polyComp]
    | cons b bs =>
      intro m
      simp only [polyAdd]
      rw [polyComp_cons, polyComp_cons, polyComp_cons, polyCoeff_add, polyCoeff_add, polyCoeff_add]
      have hmul := PolyEq.trans (PolyEq.mul_right Q (iha bs)) (polyMul_add Q (polyComp as Q) (polyComp bs Q)) m
      rw [hmul, polyCoeff_add]
      cases m <;> simp <;> omega

theorem polyComp_scale (c : Int) (A Q : IntPoly) :
    PolyEq (polyComp (polyScale c A) Q) (polyScale c (polyComp A Q)) := by
  induction A with
  | nil => intro m; simp [polyScale, polyComp]
  | cons a as ih =>
    intro m
    simp only [polyScale, polyComp_cons]
    rw [polyCoeff_add, polyCoeff_scale, polyCoeff_add, Int.mul_add]
    congr 1
    · cases m <;> simp
    · rw [PolyEq.mul_right Q ih m, polyMul_scale Q c (polyComp as Q) m, polyCoeff_scale]

theorem polyComp_zero_cons (A Q : IntPoly) :
    PolyEq (polyComp (0 :: A) Q) (polyMul Q (polyComp A Q)) := by
  intro m
  rw [polyComp_cons, polyCoeff_add]
  cases m <;> simp

theorem polyComp_mul (A B Q : IntPoly) :
    PolyEq (polyComp (polyMul A B) Q) (polyMul (polyComp A Q) (polyComp B Q)) := by
  induction A with
  | nil =>
    intro m
    simp only [polyMul, polyComp, polyCoeff_nil]
  | cons a as ih =>
    rw [polyMul_cons, polyComp_cons]
    apply PolyEq.trans (polyComp_add (polyScale a B) (0 :: polyMul as B) Q)
    apply PolyEq.trans (PolyEq.add_congr (polyComp_scale a B Q)
      (PolyEq.trans (polyComp_zero_cons (polyMul as B) Q) (PolyEq.mul_right Q ih)))
    apply PolyEq.symm
    apply PolyEq.trans (polyAdd_mul [a] (polyMul Q (polyComp as Q)) (polyComp B Q))
    apply PolyEq.add_congr (polyMul_const_left a (polyComp B Q))
    exact polyMul_assoc Q (polyComp as Q) (polyComp B Q)

theorem polyComp_pow (A : IntPoly) (n : Nat) (Q : IntPoly) :
    PolyEq (polyComp (polyPow A n) Q) (polyPow (polyComp A Q) n) := by
  induction n with
  | zero =>
    intro m
    change polyCoeff (polyAdd [1] (polyMul Q [])) m = polyCoeff [1] m
    rw [polyCoeff_add, polyMul_nil_right Q m, polyCoeff_nil, Int.add_zero]
  | succ k ih =>
    unfold polyPow
    exact PolyEq.trans (polyComp_mul A (polyPow A k) Q) (PolyEq.mul_right (polyComp A Q) ih)

theorem polyComp_X (P : IntPoly) : PolyEq (polyComp P [0, 1]) P := by
  induction P with
  | nil => exact PolyEq.refl _
  | cons c cs ih =>
    intro k
    rw [polyComp_cons, polyCoeff_add]
    have hmul : PolyEq (polyMul [0, 1] (polyComp cs [0, 1])) (0 :: cs) := by
      apply PolyEq.trans (PolyEq.mul_right [0, 1] ih)
      intro idx
      rw [polyMul_cons, polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
      cases idx with
      | zero => rfl
      | succ j =>
        simp only [polyCoeff_cons_succ, polyCoeff_add, polyCoeff_scale, Int.one_mul]
        have hz : polyCoeff (0 :: polyMul [] cs) j = 0 := by cases j <;> rfl
        rw [hz, Int.add_zero]
    rw [hmul k]
    cases k <;> simp

theorem polyComp_comp (P Q R : IntPoly) :
    PolyEq (polyComp (polyComp P Q) R) (polyComp P (polyComp Q R)) := by
  induction P with
  | nil => exact PolyEq.refl _
  | cons c cs ih =>
    rw [polyComp_cons, polyComp_cons]
    apply PolyEq.trans (polyComp_add [c] (polyMul Q (polyComp cs Q)) R)
    apply PolyEq.add_congr
    · intro k
      change polyCoeff (polyAdd [c] (polyMul R [])) k = polyCoeff [c] k
      rw [polyCoeff_add, polyMul_nil_right R k, polyCoeff_nil, Int.add_zero]
    · apply PolyEq.trans (polyComp_mul Q (polyComp cs Q) R)
      exact PolyEq.mul_right (polyComp Q R) ih

/-! ### Negated Variable `P(-X)`, Even Spreading `W(X^2)`, and Even Extraction -/

def polyNegVarAux : Bool → IntPoly → IntPoly
  | _, [] => []
  | false, c :: cs => c :: polyNegVarAux true cs
  | true, c :: cs => (-c) :: polyNegVarAux false cs

def polyNegVar (P : IntPoly) : IntPoly :=
  polyNegVarAux false P

theorem polyNegVarAux_eq_comp : ∀ (P : IntPoly) (b : Bool),
    PolyEq (polyNegVarAux b P)
      (polyScale (if b then -1 else 1) (polyComp P [0, -1]))
  | [], _ => by intro k; simp [polyNegVarAux, polyComp, polyScale]
  | c :: cs, false => by
    intro k
    have ih := polyNegVarAux_eq_comp cs true
    have hmul : PolyEq (polyMul [0, -1] (polyComp cs [0, -1]))
        (0 :: polyScale (-1) (polyComp cs [0, -1])) := by
      intro idx
      rw [polyMul_cons, polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
      cases idx with
      | zero => rfl
      | succ j =>
        simp only [polyCoeff_cons_succ, polyCoeff_add, polyCoeff_scale]
        have hz : polyCoeff (0 :: polyMul [] (polyComp cs [0, -1])) j = 0 := by cases j <;> rfl
        rw [hz, Int.add_zero]
    change polyCoeff (c :: polyNegVarAux true cs) k =
           polyCoeff (polyScale 1 (polyAdd [c] (polyMul [0, -1] (polyComp cs [0, -1])))) k
    rw [polyCoeff_scale, Int.one_mul, polyCoeff_add, hmul k]
    cases k with
    | zero => simp
    | succ j =>
      change polyCoeff (polyNegVarAux true cs) j =
             0 + polyCoeff (polyScale (-1) (polyComp cs [0, -1])) j
      rw [Int.zero_add]
      exact ih j
  | c :: cs, true => by
    intro k
    have ih := polyNegVarAux_eq_comp cs false
    have hmul : PolyEq (polyMul [0, -1] (polyComp cs [0, -1]))
        (0 :: polyScale (-1) (polyComp cs [0, -1])) := by
      intro idx
      rw [polyMul_cons, polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
      cases idx with
      | zero => rfl
      | succ j =>
        simp only [polyCoeff_cons_succ, polyCoeff_add, polyCoeff_scale]
        have hz : polyCoeff (0 :: polyMul [] (polyComp cs [0, -1])) j = 0 := by cases j <;> rfl
        rw [hz, Int.add_zero]
    change polyCoeff ((-c) :: polyNegVarAux false cs) k =
           polyCoeff (polyScale (-1) (polyAdd [c] (polyMul [0, -1] (polyComp cs [0, -1])))) k
    rw [polyCoeff_scale, polyCoeff_add, hmul k]
    cases k with
    | zero => simp
    | succ j =>
      change polyCoeff (polyNegVarAux false cs) j =
             (-1) * (0 + polyCoeff (polyScale (-1) (polyComp cs [0, -1])) j)
      have hij : polyCoeff (polyNegVarAux false cs) j = polyCoeff (polyComp cs [0, -1]) j := by
        have h := ih j
        change polyCoeff (polyNegVarAux false cs) j =
               polyCoeff (polyScale 1 (polyComp cs [0, -1])) j at h
        rw [polyCoeff_scale, Int.one_mul] at h
        exact h
      rw [hij, Int.zero_add, polyCoeff_scale]
      omega

theorem polyNegVar_eq_comp (P : IntPoly) :
    PolyEq (polyNegVar P) (polyComp P [0, -1]) := by
  intro k
  have h := polyNegVarAux_eq_comp P false k
  change polyCoeff (polyNegVar P) k = polyCoeff (polyScale 1 (polyComp P [0, -1])) k at h
  rw [polyCoeff_scale, Int.one_mul] at h
  exact h

def polyExtractEven : IntPoly → IntPoly
  | [] => []
  | [c] => [c]
  | c :: _ :: cs => c :: polyExtractEven cs

theorem polyCoeff_extractEven : ∀ (P : IntPoly) (k : Nat),
    polyCoeff (polyExtractEven P) k = polyCoeff P (2 * k)
  | [], _ => rfl
  | [c], 0 => rfl
  | [_], _ + 1 => rfl
  | c :: _ :: _, 0 => rfl
  | _ :: _ :: cs, k + 1 => by
    simp only [polyExtractEven, polyCoeff_cons_succ, polyCoeff_extractEven cs k]
    have h : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [h]
    rfl

def polySpreadEven : IntPoly → IntPoly
  | [] => []
  | c :: cs => c :: 0 :: polySpreadEven cs

theorem polySpreadEven_eq_comp (W : IntPoly) :
    PolyEq (polySpreadEven W) (polyComp W [0, 0, 1]) := by
  induction W with
  | nil => exact PolyEq.refl _
  | cons c cs ih =>
    intro k
    simp only [polySpreadEven, polyComp_cons, polyCoeff_add]
    have hmul : PolyEq (polyMul [0, 0, 1] (polyComp cs [0, 0, 1]))
        (0 :: 0 :: polySpreadEven cs) := by
      apply PolyEq.trans (PolyEq.mul_right [0, 0, 1] (PolyEq.symm ih))
      intro idx
      rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
      cases idx with
      | zero => rfl
      | succ j1 =>
        simp only [polyCoeff_cons_succ]
        rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
        cases j1 with
        | zero => rfl
        | succ j2 =>
          simp only [polyCoeff_cons_succ]
          rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.one_mul]
          have hz : polyCoeff (0 :: polyMul [] (polySpreadEven cs)) j2 = 0 := by
            cases j2 <;> rfl
          rw [hz, Int.add_zero]
    rw [hmul k]
    cases k with
    | zero => simp
    | succ j1 =>
      cases j1 <;> simp

theorem polyCoeff_spreadEven : ∀ (W : IntPoly) (k : Nat),
    polyCoeff (polySpreadEven W) (2 * k) = polyCoeff W k ∧
    polyCoeff (polySpreadEven W) (2 * k + 1) = 0
  | [], _ => ⟨rfl, rfl⟩
  | c :: _, 0 => ⟨rfl, rfl⟩
  | c :: cs, k + 1 => by
    have ih := polyCoeff_spreadEven cs k
    refine ⟨?_, ?_⟩
    · have h1 : 2 * (k + 1) = (2 * k) + 2 := by omega
      rw [h1]
      exact ih.1
    · have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h2]
      exact ih.2

theorem polySpreadEven_extractEven {F : IntPoly}
    (heven : ∀ k : Nat, polyCoeff F (2 * k + 1) = 0) :
    PolyEq (polySpreadEven (polyExtractEven F)) F := by
  intro m
  by_cases hm : m % 2 = 0
  · have hk : m = 2 * (m / 2) := by omega
    rw [hk, (polyCoeff_spreadEven (polyExtractEven F) (m / 2)).1, polyCoeff_extractEven]
  · have hk : m = 2 * (m / 2) + 1 := by omega
    rw [hk, (polyCoeff_spreadEven (polyExtractEven F) (m / 2)).2, heven (m / 2)]

/-! ### Homogenized Affine Substitution `polyHomAffine α β γ N P = ∑_{k=0}^N P_k γ^(N-k) (α X + β)^k` -/

def polyHomAffine (α β γ : Int) (N : Nat) (P : IntPoly) : IntPoly :=
  match N with
  | 0 => [polyCoeff P 0]
  | m + 1 =>
    polyAdd (polyScale γ (polyHomAffine α β γ m P))
            (polyScale (polyCoeff P (m + 1)) (polyPow [β, α] (m + 1)))

/-- Integer evaluation `P(x)` in `Int`. -/
def polyEvalInt : IntPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEvalInt cs x

theorem polyEvalInt_add (P Q : IntPoly) (x : Int) :
    polyEvalInt (polyAdd P Q) x = polyEvalInt P x + polyEvalInt Q x := by
  induction P generalizing Q with
  | nil => simp [polyAdd, polyEvalInt]
  | cons p ps ih =>
    cases Q with
    | nil => simp [polyAdd, polyEvalInt]
    | cons q qs =>
      simp only [polyAdd, polyEvalInt, ih qs]
      grind

theorem polyEvalInt_scale (c : Int) (P : IntPoly) (x : Int) :
    polyEvalInt (polyScale c P) x = c * polyEvalInt P x := by
  induction P with
  | nil => simp [polyScale, polyEvalInt]
  | cons p ps ih =>
    simp only [polyScale, polyEvalInt, ih]
    grind

theorem polyEvalInt_mul (P Q : IntPoly) (x : Int) :
    polyEvalInt (polyMul P Q) x = polyEvalInt P x * polyEvalInt Q x := by
  induction P with
  | nil => simp [polyMul, polyEvalInt]
  | cons p ps ih =>
    simp only [polyMul, polyEvalInt_add, polyEvalInt_scale, polyEvalInt, ih]
    grind

theorem polyEvalInt_pow (P : IntPoly) (n : Nat) (x : Int) :
    polyEvalInt (polyPow P n) x = intPow (polyEvalInt P x) n := by
  induction n with
  | zero => simp [polyPow, polyEvalInt, intPow]
  | succ k ih =>
    simp only [polyPow, polyEvalInt_mul, ih, intPow]

theorem polyEvalInt_eq_of_PolyEq {P Q : IntPoly} (h : PolyEq P Q) (x : Int) :
    polyEvalInt P x = polyEvalInt Q x := by
  have htrim : ∀ A : IntPoly, polyEvalInt (polyTrim A) x = polyEvalInt A x := by
    intro A
    induction A with
    | nil => rfl
    | cons a as iha =>
      unfold polyTrim
      generalize ht : polyTrim as = ts
      rw [ht] at iha
      cases ts with
      | nil =>
        by_cases ha : (a == 0) = true
        · have ha0 : a = 0 := eq_of_beq ha
          simp only [ha, ↓reduceIte]
          simp [polyEvalInt, ← iha, ha0]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          simp [polyEvalInt, ← iha]
      | cons t ts' =>
        change a + x * polyEvalInt (t :: ts') x = a + x * polyEvalInt as x
        rw [iha]
  rw [← htrim P, ← htrim Q, polyTrim_eq_of_PolyEq h]

end FermatPoly
