module

public import FermatPoly.GaussDumas

@[expose] public section

/-!
# Pseudo-Euclidean Polynomial GCD & Capelli's Even-Polynomial Equivalence (`FermatPoly/Capelli.lean`)

Establishes in pure core Lean 4 (`Init` only):
1. Integral-domain cancellation `polyMul_left_cancel` in `ℤ[X]`;
2. Cleared-denominator pseudo-Euclidean polynomial GCD & integer Bézout identity;
3. Existence of a `ℚ`-irreducible factor for every polynomial of positive degree;
4. **Capelli's Even-Polynomial Equivalence**: for every `W ∈ ℤ[w]`, `W(u²)` is `ℚ`-irreducible
   if and only if `W(w)` is `ℚ`-irreducible and `W(u²)` admits no conjugate splitting
   `m₁ • W(u²) = m₂ • (G(u) G(-u))` (`m₁ ≥ 1`, `m₂ ≠ 0`, `deg G ≥ 1`).
-/

namespace FermatPoly

/-! ### Cancellation & Even-Polynomial Degree Laws -/

theorem polyMul_eq_zero_iff {A B : IntPoly}
    (h : PolyEq (polyMul A B) []) :
    polyTrim A = [] ∨ polyTrim B = [] := by
  by_cases hA : polyTrim A = []
  · exact Or.inl hA
  · right
    by_contra hB
    have hne := (polyDeg_mul hA hB).1
    have htrim := polyTrim_eq_of_PolyEq h
    exact hne htrim

theorem polyMul_left_cancel {A B1 B2 : IntPoly}
    (hA : polyTrim A ≠ [])
    (heq : PolyEq (polyMul A B1) (polyMul A B2)) :
    PolyEq B1 B2 := by
  have hdiff : PolyEq (polyMul A (polySub B1 B2)) [] := by
    intro k
    have hadd : PolyEq (polyAdd (polyMul A (polySub B1 B2)) (polyMul A B2)) (polyMul A B1) := by
      apply PolyEq.trans (PolyEq.symm (polyMul_add A (polySub B1 B2) B2))
      apply PolyEq.mul_right A
      intro idx
      rw [polyCoeff_add, polyCoeff_sub]
      omega
    have hk := hadd k
    rw [polyCoeff_add, heq k] at hk
    have hz : polyCoeff (polyMul A (polySub B1 B2)) k = 0 := by omega
    rw [hz]; rfl
  rcases polyMul_eq_zero_iff hdiff with hAnil | hSubNil
  · exact False.elim (hA hAnil)
  · intro k
    have h0 := (polyTrim_eq_nil_iff (polySub B1 B2)).mp hSubNil k
    rw [polyCoeff_sub] at h0
    omega

theorem polyDeg_spreadEven {W : IntPoly} (hW : polyTrim W ≠ []) :
    polyTrim (polySpreadEven W) ≠ [] ∧
    polyDeg (polySpreadEven W) = 2 * polyDeg W := by
  let d := polyDeg W
  have htop : polyCoeff (polySpreadEven W) (2 * d) ≠ 0 := by
    rw [(polyCoeff_spreadEven W d).1, polyCoeff_deg_eq_lead W hW]
    exact polyLead_ne_zero hW
  have hgt : ∀ k : Nat, 2 * d < k → polyCoeff (polySpreadEven W) k = 0 := by
    intro k hk
    by_cases hev : k % 2 = 0
    · have hk_eq : k = 2 * (k / 2) := by omega
      rw [hk_eq, (polyCoeff_spreadEven W (k / 2)).1]
      exact polyCoeff_gt_deg W (k / 2) (by omega)
    · have hk_eq : k = 2 * (k / 2) + 1 := by omega
      rw [hk_eq, (polyCoeff_spreadEven W (k / 2)).2]
  exact ⟨polyTrim_ne_nil_of_coeff_ne_zero htop, (polyDeg_eq_of_lead htop hgt).1⟩

theorem polyDeg_negVar (P : IntPoly) :
    polyDeg (polyNegVar P) = polyDeg P := by
  rw [polyDeg_eq_of_PolyEq (polyNegVar_eq_comp P),
      polyDeg_eq_of_PolyEq (polyComp_monom_linear_eq_scalePow (-1) P),
      polyDeg_scalePow (by decide : (-1 : Int) ≠ 0) P]

theorem irreducible_negVar_iff (P : IntPoly) :
    IsIrreducibleQPoly (polyNegVar P) ↔ IsIrreducibleQPoly P := by
  rw [irreducible_polyEq_iff (polyNegVar_eq_comp P)]
  exact irreducible_comp_linear_iff (by decide : (-1 : Int) ≠ 0) 0 P

theorem polyNegVar_negVar (P : IntPoly) :
    PolyEq (polyNegVar (polyNegVar P)) P := by
  apply PolyEq.trans (polyNegVar_eq_comp (polyNegVar P))
  apply PolyEq.trans (polyComp_congr_left [0, -1] (polyNegVar_eq_comp P))
  apply PolyEq.trans (polyComp_comp P [0, -1] [0, -1])
  have hlin : PolyEq (polyComp [0, -1] [0, -1]) [0, 1] := by
    intro k
    cases k with
    | zero => simp [polyComp, polyAdd, polyMul, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyComp, polyAdd, polyMul, polyScale]
      | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
  exact PolyEq.trans (polyComp_congr_right P hlin) (polyComp_X P)

theorem polyNegVar_mul (A B : IntPoly) :
    PolyEq (polyNegVar (polyMul A B)) (polyMul (polyNegVar A) (polyNegVar B)) := by
  apply PolyEq.trans (polyNegVar_eq_comp (polyMul A B))
  apply PolyEq.trans (polyComp_mul A B [0, -1])
  exact PolyEq.trans
    (PolyEq.mul_left _ (PolyEq.symm (polyNegVar_eq_comp A)))
    (PolyEq.mul_right _ (PolyEq.symm (polyNegVar_eq_comp B)))

theorem polyNegVar_scale (c : Int) (P : IntPoly) :
    PolyEq (polyNegVar (polyScale c P)) (polyScale c (polyNegVar P)) := by
  apply PolyEq.trans (polyNegVar_eq_comp (polyScale c P))
  apply PolyEq.trans (polyComp_scale c P [0, -1])
  exact PolyEq.scale_congr c (PolyEq.symm (polyNegVar_eq_comp P))

theorem polyNegVar_spreadEven (W : IntPoly) :
    PolyEq (polyNegVar (polySpreadEven W)) (polySpreadEven W) := by
  apply PolyEq.trans (polyNegVar_eq_comp (polySpreadEven W))
  apply PolyEq.trans (polyComp_congr_left [0, -1] (polySpreadEven_eq_comp W))
  apply PolyEq.trans (polyComp_comp W [0, 0, 1] [0, -1])
  have hsq : PolyEq (polyComp [0, 0, 1] [0, -1]) [0, 0, 1] := by
    intro k
    cases k with
    | zero => simp [polyComp, polyAdd, polyMul, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyComp, polyAdd, polyMul, polyScale]
      | succ j2 =>
        cases j2 with
        | zero => simp [polyComp, polyAdd, polyMul, polyScale]
        | succ j3 => simp [polyComp, polyAdd, polyMul, polyScale]
  exact PolyEq.trans (polyComp_congr_right W hsq) (PolyEq.symm (polySpreadEven_eq_comp W))

/-! ### Pseudo-Euclidean Polynomial GCD & Integer Bézout Identity -/

def polyMonom (c : Int) : Nat → IntPoly
  | 0 => [c]
  | k + 1 => 0 :: polyMonom c k

theorem polyCoeff_monom (c : Int) (m k : Nat) :
    polyCoeff (polyMonom c m) k = if k = m then c else 0 := by
  induction m generalizing k with
  | zero => cases k <;> simp [polyMonom]
  | succ m' ihm =>
    cases k with
    | zero => simp [polyMonom]
    | succ k' =>
      simp only [polyMonom, polyCoeff_cons_succ, ihm k']
      by_cases h : k' = m'
      · subst h; simp
      · have h' : k' + 1 ≠ m' + 1 := by omega
        simp only [h', h, ↓reduceIte]

theorem polyMul_monom_coeff (c : Int) (m : Nat) (B : IntPoly) (k : Nat) :
    polyCoeff (polyMul (polyMonom c m) B) k =
      if m ≤ k then c * polyCoeff B (k - m) else 0 := by
  rw [polyCoeff_mul]
  by_cases hle : m ≤ k
  · simp only [hle, ↓reduceIte]
    rw [finSumInt_eq_single m (by omega)]
    · simp [polyCoeff_monom]
    · intro i _ hne; rw [polyCoeff_monom]; simp [hne]
  · simp only [hle, ↓reduceIte]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero_fn (k + 1)
    · intro i hi
      have hne : i ≠ m := by omega
      rw [polyCoeff_monom]; simp [hne]

structure PseudoGcdSpec (A B : IntPoly) where
  G : IntPoly
  G_ne : polyTrim G ≠ []
  mA : Nat
  mB : Nat
  hmA : 1 ≤ mA
  hmB : 1 ≤ mB
  QA : IntPoly
  QB : IntPoly
  divA : PolyEq (polyScale (Int.ofNat mA) A) (polyMul G QA)
  divB : PolyEq (polyScale (Int.ofNat mB) B) (polyMul G QB)
  U : IntPoly
  V : IntPoly
  mG : Nat
  hmG : 1 ≤ mG
  bezout : PolyEq (polyAdd (polyMul U A) (polyMul V B)) (polyScale (Int.ofNat mG) G)

def PseudoGcdSpec.swap {A B : IntPoly} (h : PseudoGcdSpec B A) : PseudoGcdSpec A B where
  G := h.G
  G_ne := h.G_ne
  mA := h.mB
  mB := h.mA
  hmA := h.hmB
  hmB := h.hmA
  QA := h.QB
  QB := h.QA
  divA := h.divB
  divB := h.divA
  U := h.V
  V := h.U
  mG := h.mG
  hmG := h.hmG
  bezout := PolyEq.trans (polyAdd_comm _ _) h.bezout

noncomputable def pseudo_gcd_step {A B : IntPoly}
    (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ []) (hle : polyDeg B ≤ polyDeg A)
    (rec_fn : ∀ C D : IntPoly, polyTrim C ≠ [] → polyTrim D ≠ [] →
      polyDeg C + polyDeg D < polyDeg A + polyDeg B → PseudoGcdSpec C D) :
    PseudoGcdSpec A B := by
  let dA := polyDeg A
  let dB := polyDeg B
  let a := polyLead A
  let b := polyLead B
  have hb_ne : b ≠ 0 := polyLead_ne_zero hB
  let mb : Nat := b.natAbs
  have hmb_pos : 1 ≤ mb := by have := Int.natAbs_ne_zero.mpr hb_ne; omega
  let sb : Int := if 0 ≤ b then 1 else -1
  have hsb_mul : sb * b = Int.ofNat mb := int_sgn_mul_eq_natAbs b
  let M : IntPoly := polyMonom (sb * a) (dA - dB)
  let R : IntPoly := polySub (polyScale (Int.ofNat mb) A) (polyMul M B)
  have hR_ge : ∀ k : Nat, dA ≤ k → polyCoeff R k = 0 := by
    intro k hk
    dsimp only [R, M]
    rw [polyCoeff_sub, polyCoeff_scale, polyMul_monom_coeff]
    have h1 : dA - dB ≤ k := by omega
    simp only [h1, ↓reduceIte]
    by_cases heq : k = dA
    · subst heq
      have hsub : dA - (dA - dB) = dB := by omega
      rw [hsub, polyCoeff_deg_eq_lead A hA, polyCoeff_deg_eq_lead B hB]
      change Int.ofNat mb * a - (sb * a) * b = 0
      have : (sb * a) * b = (sb * b) * a := by grind
      rw [this, hsb_mul]; omega
    · rw [polyCoeff_gt_deg A k (by omega), polyCoeff_gt_deg B (k - (dA - dB)) (by omega)]
      simp
  by_cases hR_nil : polyTrim R = []
  · have hR0 : ∀ k, polyCoeff R k = 0 := (polyTrim_eq_nil_iff R).mp hR_nil
    have hdivA : PolyEq (polyScale (Int.ofNat mb) A) (polyMul B M) := by
      intro k
      have hk := hR0 k
      dsimp only [R] at hk
      rw [polyCoeff_sub] at hk
      rw [polyMul_comm B M k]
      omega
    refine {
      G := B
      G_ne := hB
      mA := mb
      mB := 1
      hmA := hmb_pos
      hmB := Nat.le_refl 1
      QA := M
      QB := [1]
      divA := hdivA
      divB := by intro k; rw [polyMul_comm B [1] k, polyMul_const_left 1 B k]; rfl
      U := []
      V := [1]
      mG := 1
      hmG := Nat.le_refl 1
      bezout := by
        intro k
        rw [polyCoeff_add, polyMul_const_left 1 B k, polyCoeff_scale, polyCoeff_scale]
        show 0 + 1 * polyCoeff B k = 1 * polyCoeff B k
        omega
    }
  · have hdA_pos : 1 ≤ dA := by
      by_contra h0
      apply hR_nil
      apply (polyTrim_eq_nil_iff R).mpr
      intro k; exact hR_ge k (by omega)
    have hdegR : polyDeg R ≤ dA - 1 := by
      apply polyDeg_le_of_gt_zero
      intro k hk; exact hR_ge k (by omega)
    have hrec : PseudoGcdSpec B R := rec_fn B R hB hR_nil (by omega)
    refine {
      G := hrec.G
      G_ne := hrec.G_ne
      mA := hrec.mA * hrec.mB * mb
      mB := hrec.mA
      hmA := Nat.mul_le_mul (Nat.mul_le_mul hrec.hmA hrec.hmB) hmb_pos
      hmB := hrec.hmA
      QA := polyAdd (polyScale (Int.ofNat hrec.mA) hrec.QB)
                    (polyScale (Int.ofNat hrec.mB) (polyMul M hrec.QA))
      QB := hrec.QA
      divA := by
        intro k
        have hAR : PolyEq (polyScale (Int.ofNat mb) A) (polyAdd R (polyMul M B)) := by
          intro idx; dsimp only [R]; rw [polyCoeff_add, polyCoeff_sub]; omega
        have h1 : polyCoeff (polyScale (Int.ofNat (hrec.mA * hrec.mB * mb)) A) k =
            Int.ofNat hrec.mA * polyCoeff (polyScale (Int.ofNat hrec.mB) R) k +
            Int.ofNat hrec.mB * polyCoeff (polyMul M (polyScale (Int.ofNat hrec.mA) B)) k := by
          rw [polyCoeff_scale, polyCoeff_scale, polyMul_scale M (Int.ofNat hrec.mA) B k,
              polyCoeff_scale]
          have hk_ar := hAR k
          rw [polyCoeff_scale, polyCoeff_add] at hk_ar
          have hcast : Int.ofNat (hrec.mA * hrec.mB * mb) * polyCoeff A k =
              Int.ofNat hrec.mA * Int.ofNat hrec.mB * (Int.ofNat mb * polyCoeff A k) := by
            push_cast; grind
          rw [hcast, hk_ar]; grind
        rw [h1, hrec.divB k]
        have hMB : PolyEq (polyMul M (polyScale (Int.ofNat hrec.mA) B))
            (polyMul hrec.G (polyMul M hrec.QA)) := by
          apply PolyEq.trans (PolyEq.mul_right M hrec.divA)
          apply PolyEq.trans (PolyEq.symm (polyMul_assoc M hrec.G hrec.QA))
          apply PolyEq.trans (PolyEq.mul_left hrec.QA (polyMul_comm M hrec.G))
          exact polyMul_assoc hrec.G M hrec.QA
        rw [hMB k, polyMul_add hrec.G _ _ k, polyCoeff_add,
            polyMul_scale hrec.G (Int.ofNat hrec.mA) hrec.QB k, polyCoeff_scale,
            polyMul_scale hrec.G (Int.ofNat hrec.mB) (polyMul M hrec.QA) k, polyCoeff_scale]
      divB := hrec.divA
      U := polyScale (Int.ofNat mb) hrec.V
      V := polySub hrec.U (polyMul hrec.V M)
      mG := hrec.mG
      hmG := hrec.hmG
      bezout := by
        apply PolyEq.trans _ hrec.bezout
        intro k
        rw [polyCoeff_add, polyCoeff_add]
        have hleft : polyCoeff (polyMul (polyScale (Int.ofNat mb) hrec.V) A) k =
            polyCoeff (polyMul hrec.V (polyScale (Int.ofNat mb) A)) k := by
          rw [polyScale_mul, polyMul_scale]
        have hsub_eq : PolyEq (polySub hrec.U (polyMul hrec.V M))
            (polyAdd hrec.U (polyScale (-1) (polyMul hrec.V M))) := by
          intro idx; unfold polySub
          rw [polyCoeff_add, polyCoeff_add, polyCoeff_neg, polyCoeff_scale]; omega
        have hright : polyCoeff (polyMul (polySub hrec.U (polyMul hrec.V M)) B) k =
            polyCoeff (polyMul hrec.U B) k - polyCoeff (polyMul hrec.V (polyMul M B)) k := by
          rw [PolyEq.mul_left B hsub_eq k, polyAdd_mul _ _ B k, polyCoeff_add,
              polyScale_mul (-1) (polyMul hrec.V M) B k, polyCoeff_scale,
              polyMul_assoc hrec.V M B k]; omega
        have hVR : polyCoeff (polyMul hrec.V R) k =
            polyCoeff (polyMul hrec.V (polyScale (Int.ofNat mb) A)) k -
            polyCoeff (polyMul hrec.V (polyMul M B)) k := by
          have hR_def : PolyEq R
              (polyAdd (polyScale (Int.ofNat mb) A) (polyScale (-1) (polyMul M B))) := by
            intro idx; dsimp only [R]; unfold polySub
            simp only [polyCoeff_add, polyCoeff_neg, polyCoeff_scale]; omega
          rw [PolyEq.mul_right hrec.V hR_def k, polyMul_add hrec.V _ _ k, polyCoeff_add,
              polyMul_scale hrec.V (-1) (polyMul M B) k, polyCoeff_scale]; omega
        rw [hleft, hright, hVR]; omega
    }

noncomputable def exists_pseudo_gcd_of_sum : ∀ (s : Nat) (A B : IntPoly),
    polyTrim A ≠ [] → polyTrim B ≠ [] →
    polyDeg A + polyDeg B = s →
    PseudoGcdSpec A B := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro A B hA hB _
    by_cases hle : polyDeg B ≤ polyDeg A
    · exact pseudo_gcd_step hA hB hle (fun C D hC hD hlt =>
        ih (polyDeg C + polyDeg D) (by omega) C D hC hD rfl)
    · exact PseudoGcdSpec.swap (pseudo_gcd_step hB hA (by omega) (fun C D hC hD hlt =>
        ih (polyDeg C + polyDeg D) (by omega) C D hC hD rfl))

noncomputable def exists_pseudo_gcd (A B : IntPoly)
    (hA : polyTrim A ≠ []) (hB : polyTrim B ≠ []) :
    PseudoGcdSpec A B :=
  exists_pseudo_gcd_of_sum (polyDeg A + polyDeg B) A B hA hB rfl

theorem int_bezout_of_deg_zero {A B : IntPoly} (g : PseudoGcdSpec A B)
    (hdeg0 : polyDeg g.G = 0) :
    ∃ (U V : IntPoly) (D : Nat), 1 ≤ D ∧
      PolyEq (polyAdd (polyMul U A) (polyMul V B)) [Int.ofNat D] := by
  have hG0_ne : polyCoeff g.G 0 ≠ 0 := by
    have hlead := polyCoeff_deg_eq_lead g.G g.G_ne
    rw [hdeg0] at hlead; rw [hlead]; exact polyLead_ne_zero g.G_ne
  have hG_const : PolyEq g.G [polyCoeff g.G 0] := by
    intro k
    cases k with
    | zero => rfl
    | succ k' => rw [polyCoeff_gt_deg g.G (k' + 1) (by omega)]; rfl
  let c0 : Int := Int.ofNat g.mG * polyCoeff g.G 0
  have hc0_ne : c0 ≠ 0 := Int.mul_ne_zero (int_ofNat_ne_zero g.hmG) hG0_ne
  let sgn : Int := if 0 ≤ c0 then 1 else -1
  let D : Nat := c0.natAbs
  have hD_pos : 1 ≤ D := by have := Int.natAbs_ne_zero.mpr hc0_ne; omega
  have hsgn : sgn * c0 = Int.ofNat D := int_sgn_mul_eq_natAbs c0
  refine ⟨polyScale sgn g.U, polyScale sgn g.V, D, hD_pos, ?_⟩
  intro k
  rw [polyCoeff_add, polyScale_mul sgn g.U A k, polyScale_mul sgn g.V B k,
      polyCoeff_scale, polyCoeff_scale, ← Int.mul_add, ← polyCoeff_add,
      g.bezout k, polyCoeff_scale, hG_const k]
  cases k with
  | zero => simp only [polyCoeff_cons_zero]; exact hsgn
  | succ _ => simp

/-! ### Existence of an Irreducible Factor & Capelli's Even-Polynomial Equivalence -/

theorem exists_irreducible_factor : ∀ (P : IntPoly), 1 ≤ polyDeg P →
    ∃ (A B : IntPoly) (m : Nat),
      1 ≤ m ∧ IsIrreducibleQPoly A ∧ polyTrim B ≠ [] ∧
      PolyEq (polyScale (Int.ofNat m) P) (polyMul A B) := by
  suffices hwf : ∀ (d : Nat) (P : IntPoly), polyDeg P = d → 1 ≤ d →
      ∃ (A B : IntPoly) (m : Nat),
        1 ≤ m ∧ IsIrreducibleQPoly A ∧ polyTrim B ≠ [] ∧
        PolyEq (polyScale (Int.ofNat m) P) (polyMul A B) from
    fun P hd => hwf (polyDeg P) P rfl hd
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro P hdeg hd1
    by_cases hirr : IsIrreducibleQPoly P
    · refine ⟨P, [1], 1, Nat.le_refl 1, hirr, by decide, ?_⟩
      intro k
      rw [polyMul_comm P [1] k, polyMul_const_left 1 P k]
      rfl
    · have hred : ∃ (m1 : Nat) (A1 B1 : IntPoly),
          1 ≤ m1 ∧ 1 ≤ polyDeg A1 ∧ 1 ≤ polyDeg B1 ∧
          PolyEq (polyScale (Int.ofNat m1) P) (polyMul A1 B1) := by
        by_contra hnone
        apply hirr
        refine ⟨by omega, fun m1 A1 B1 hm1 hdA hdB heq => hnone ⟨m1, A1, B1, hm1, hdA, hdB, heq⟩⟩
      obtain ⟨m1, A1, B1, hm1, hdA1, hdB1, heq1⟩ := hred
      have hA1_ne : polyTrim A1 ≠ [] := by intro h; simp [polyDeg, h] at hdA1
      have hB1_ne : polyTrim B1 ≠ [] := by intro h; simp [polyDeg, h] at hdB1
      have hP_ne : polyTrim P ≠ [] := by intro h; simp [polyDeg, h] at hdeg; omega
      have hd_sum : polyDeg A1 + polyDeg B1 = d := by
        have hm := (polyDeg_mul hA1_ne hB1_ne).2.1
        have hs := (polyDeg_scale_nonzero (c := Int.ofNat m1) (int_ofNat_ne_zero hm1) hP_ne).2.1
        rw [← polyDeg_eq_of_PolyEq heq1, hs, hdeg] at hm
        exact hm.symm
      obtain ⟨A, Q, m2, hm2, hirrA, hQ_ne, heq2⟩ :=
        ih (polyDeg A1) (by omega) A1 rfl hdA1
      refine ⟨A, polyMul Q B1, m2 * m1, Nat.mul_le_mul hm2 hm1, hirrA,
        (polyDeg_mul hQ_ne hB1_ne).1, ?_⟩
      intro k
      have h1 : polyCoeff (polyScale (Int.ofNat (m2 * m1)) P) k =
          polyCoeff (polyScale (Int.ofNat m2) (polyScale (Int.ofNat m1) P)) k := by
        rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale]
        simp only [Int.ofNat_eq_natCast]; push_cast; grind
      rw [h1, PolyEq.scale_congr (Int.ofNat m2) heq1 k,
          ← polyScale_mul (Int.ofNat m2) A1 B1 k,
          PolyEq.mul_left B1 heq2 k,
          polyMul_assoc A Q B1 k]

theorem polyExtractEven_mul_spreadEven {A B : IntPoly}
    (hA : ∀ k : Nat, polyCoeff A (2 * k + 1) = 0)
    (hB : ∀ k : Nat, polyCoeff B (2 * k + 1) = 0) :
    PolyEq (polyMul (polyExtractEven A) (polyExtractEven B))
           (polyExtractEven (polyMul A B)) := by
  -- Note: polySpreadEven (A_half * B_half) = comp(A_half * B_half, u^2) = comp(A_half, u^2) * comp(B_half, u^2) = A * B!
  have hsp : PolyEq (polySpreadEven (polyMul (polyExtractEven A) (polyExtractEven B)))
      (polyMul A B) := by
    apply PolyEq.trans (polySpreadEven_eq_comp _)
    apply PolyEq.trans (polyComp_mul _ _ [0, 0, 1])
    have h1 := PolyEq.trans (PolyEq.symm (polySpreadEven_eq_comp _)) (polySpreadEven_extractEven hA)
    have h2 := PolyEq.trans (PolyEq.symm (polySpreadEven_eq_comp _)) (polySpreadEven_extractEven hB)
    exact PolyEq.trans (PolyEq.mul_left _ h1) (PolyEq.mul_right _ h2)
  intro k
  rw [polyCoeff_extractEven, ← (polyCoeff_spreadEven _ k).1, hsp (2 * k)]

theorem even_coeffs_of_eq_negVar {P : IntPoly} (h : PolyEq (polyNegVar P) P) :
    ∀ k : Nat, polyCoeff P (2 * k + 1) = 0 := by
  intro k
  have hk := h (2 * k + 1)
  rw [polyNegVar_eq_comp P (2 * k + 1),
      polyComp_monom_linear_eq_scalePow (-1) P (2 * k + 1),
      polyCoeff_scalePow, intPow_neg_one_odd k] at hk
  omega

/-- **Capelli's Even-Polynomial Equivalence**:
    For every `W : IntPoly`, `W(u²)` (`polySpreadEven W`) is `ℚ`-irreducible if and only if
    `W(w)` is `ℚ`-irreducible and `W(u²)` admits no conjugate splitting `G(u) G(-u)`. -/
theorem capelli_even_irreducible_iff (W : IntPoly) :
    IsIrreducibleQPoly (polySpreadEven W) ↔
    (IsIrreducibleQPoly W ∧ ¬ HasConjugateSplit (polySpreadEven W)) := by
  let F := polySpreadEven W
  constructor
  · intro hF
    have hW_ne : polyTrim W ≠ [] := by
      intro hnil
      have hW0 : PolyEq W [] := fun k => (polyTrim_eq_nil_iff W).mp hnil k
      have h0 : PolyEq (polySpreadEven W) [] :=
        PolyEq.trans (polySpreadEven_eq_comp W) (polyComp_congr_left [0, 0, 1] hW0)
      have hd0 : polyDeg (polySpreadEven W) = 0 := polyDeg_eq_of_PolyEq h0
      have h1 : 1 ≤ polyDeg (polySpreadEven W) := hF.1
      omega
    have hdegF : polyDeg (polySpreadEven W) = 2 * polyDeg W := (polyDeg_spreadEven hW_ne).2
    refine ⟨⟨by have h1 : 1 ≤ polyDeg (polySpreadEven W) := hF.1; omega, ?_⟩, ?_⟩
    · intro m A B hm hdA hdB heq
      have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
      have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
      apply hF.2 m (polySpreadEven A) (polySpreadEven B) hm
      · have := (polyDeg_spreadEven hAne).2; omega
      · have := (polyDeg_spreadEven hBne).2; omega
      · have h1 : PolyEq (polyScale (Int.ofNat m) F)
            (polyComp (polyScale (Int.ofNat m) W) [0, 0, 1]) :=
          PolyEq.trans (PolyEq.scale_congr (Int.ofNat m) (polySpreadEven_eq_comp W))
            (PolyEq.symm (polyComp_scale (Int.ofNat m) W [0, 0, 1]))
        apply PolyEq.trans h1
        apply PolyEq.trans (polyComp_congr_left [0, 0, 1] heq)
        apply PolyEq.trans (polyComp_mul A B [0, 0, 1])
        exact PolyEq.trans
          (PolyEq.mul_left _ (PolyEq.symm (polySpreadEven_eq_comp A)))
          (PolyEq.mul_right _ (PolyEq.symm (polySpreadEven_eq_comp B)))
    · rintro ⟨m1, m2, G, hm1, hm2, hdG, heq⟩
      have hGne : polyTrim G ≠ [] := by intro h; simp [polyDeg, h] at hdG
      apply hF.2 m1 (polyScale m2 G) (polyNegVar G) hm1
      · rw [(polyDeg_scale_nonzero hm2 hGne).2.1]; exact hdG
      · rw [polyDeg_negVar]; exact hdG
      · exact PolyEq.trans heq (PolyEq.symm (polyScale_mul m2 G (polyNegVar G)))
  · rintro ⟨hW, hNoConj⟩
    have hW_ne : polyTrim W ≠ [] := by intro h; have := hW.1; simp [polyDeg, h] at this
    obtain ⟨hF_ne, hdegF⟩ := polyDeg_spreadEven hW_ne
    refine ⟨by have := hW.1; omega, ?_⟩
    intro m0 A0 B0 hm0 hdA0 hdB0 heq0
    have hA0_ne : polyTrim A0 ≠ [] := by intro h; simp [polyDeg, h] at hdA0
    have hB0_ne : polyTrim B0 ≠ [] := by intro h; simp [polyDeg, h] at hdB0
    have hd0_sum : polyDeg A0 + polyDeg B0 = 2 * polyDeg W := by
      have hm := (polyDeg_mul hA0_ne hB0_ne).2.1
      have hs := (polyDeg_scale_nonzero (c := Int.ofNat m0) (int_ofNat_ne_zero hm0) hF_ne).2.1
      rw [← polyDeg_eq_of_PolyEq heq0, hs, hdegF] at hm
      exact hm.symm
    -- Extract a Q-irreducible factor A of A0, giving m • F = A * B with 1 ≤ deg A < 2 * deg W!
    obtain ⟨A, Q0, mA0, hmA0, hirrA, hQ0_ne, heqA0⟩ := exists_irreducible_factor A0 hdA0
    let B := polyMul Q0 B0
    let m := mA0 * m0
    have hm : 1 ≤ m := Nat.mul_le_mul hmA0 hm0
    have hA_ne : polyTrim A ≠ [] := by intro h; have := hirrA.1; simp [polyDeg, h] at this
    have hB_ne : polyTrim B ≠ [] := (polyDeg_mul hQ0_ne hB0_ne).1
    have heq : PolyEq (polyScale (Int.ofNat m) F) (polyMul A B) := by
      intro k
      have h1 : polyCoeff (polyScale (Int.ofNat (mA0 * m0)) F) k =
          polyCoeff (polyScale (Int.ofNat mA0) (polyScale (Int.ofNat m0) F)) k := by
        rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale]
        simp only [Int.ofNat_eq_natCast]; push_cast; grind
      change polyCoeff (polyScale (Int.ofNat (mA0 * m0)) F) k = polyCoeff (polyMul A (polyMul Q0 B0)) k
      rw [h1, PolyEq.scale_congr (Int.ofNat mA0) heq0 k,
          ← polyScale_mul (Int.ofNat mA0) A0 B0 k,
          PolyEq.mul_left B0 heqA0 k,
          polyMul_assoc A Q0 B0 k]
    have hd_sum : polyDeg A + polyDeg B = 2 * polyDeg W := by
      have hm_d := (polyDeg_mul hA_ne hB_ne).2.1
      have hs_d := (polyDeg_scale_nonzero (c := Int.ofNat m) (int_ofNat_ne_zero hm) hF_ne).2.1
      rw [← polyDeg_eq_of_PolyEq heq, hs_d, hdegF] at hm_d
      exact hm_d.symm
    have hdB1 : 1 ≤ polyDeg B := by
      have : polyDeg B = polyDeg Q0 + polyDeg B0 := (polyDeg_mul hQ0_ne hB0_ne).2.1
      omega
    have hdA1 : 1 ≤ polyDeg A := hirrA.1
    -- Also m • F = A(-u) * B(-u) because F(-u) = F(u)!
    have heq_neg : PolyEq (polyScale (Int.ofNat m) F)
        (polyMul (polyNegVar A) (polyNegVar B)) := by
      apply PolyEq.trans (PolyEq.scale_congr (Int.ofNat m) (PolyEq.symm (polyNegVar_spreadEven W)))
      apply PolyEq.trans (PolyEq.symm (polyNegVar_scale (Int.ofNat m) F))
      apply PolyEq.trans (polyNegVar_eq_comp _)
      apply PolyEq.trans (polyComp_congr_left [0, -1] heq)
      apply PolyEq.trans (PolyEq.symm (polyNegVar_eq_comp _))
      exact polyNegVar_mul A B
    have hAneg_ne : polyTrim (polyNegVar A) ≠ [] := by
      intro h
      have h1 : polyDeg (polyNegVar A) = polyDeg A := polyDeg_negVar A
      have h2 : polyDeg (polyNegVar A) = 0 := by simp [polyDeg, h]
      omega
    let g := exists_pseudo_gcd A (polyNegVar A) hA_ne hAneg_ne
    by_cases hdegG0 : polyDeg g.G = 0
    · -- Case 2: gcd(A(u), A(-u)) = 1 -> Bézout U * A + V * A(-u) = [D] (D ≥ 1)!
      obtain ⟨U, V, D, hD1, hbez⟩ := int_bezout_of_deg_zero g hdegG0
      -- D • B = A(-u) * Q where Q = U * B(-u) + V * B!
      let Q := polyAdd (polyMul U (polyNegVar B)) (polyMul V B)
      have hDB : PolyEq (polyScale (Int.ofNat D) B) (polyMul (polyNegVar A) Q) := by
        -- [D] * B = (U * A + V * A(-u)) * B = U * (A * B) + V * A(-u) * B
        --         = U * (A(-u) * B(-u)) + V * A(-u) * B = A(-u) * (U * B(-u) + V * B)!
        apply PolyEq.trans (PolyEq.symm (polyMul_const_left (Int.ofNat D) B))
        apply PolyEq.trans (PolyEq.mul_left B (PolyEq.symm hbez))
        apply PolyEq.trans (polyAdd_mul (polyMul U A) (polyMul V (polyNegVar A)) B)
        have hleft : PolyEq (polyMul (polyMul U A) B)
            (polyMul (polyNegVar A) (polyMul U (polyNegVar B))) := by
          apply PolyEq.trans (polyMul_assoc U A B)
          apply PolyEq.trans (PolyEq.mul_right U (PolyEq.trans (PolyEq.symm heq) heq_neg))
          apply PolyEq.trans (PolyEq.symm (polyMul_assoc U (polyNegVar A) (polyNegVar B)))
          apply PolyEq.trans (PolyEq.mul_left _ (polyMul_comm U (polyNegVar A)))
          exact polyMul_assoc (polyNegVar A) U (polyNegVar B)
        have hright : PolyEq (polyMul (polyMul V (polyNegVar A)) B)
            (polyMul (polyNegVar A) (polyMul V B)) := by
          apply PolyEq.trans (PolyEq.mul_left B (polyMul_comm V (polyNegVar A)))
          exact polyMul_assoc (polyNegVar A) V B
        exact PolyEq.trans (PolyEq.add_congr hleft hright)
          (PolyEq.symm (polyMul_add (polyNegVar A) _ _))
      have hDmF : PolyEq (polyScale (Int.ofNat (D * m)) F)
          (polyMul (polyMul A (polyNegVar A)) Q) := by
        intro k
        have h1 : polyCoeff (polyScale (Int.ofNat (D * m)) F) k =
            polyCoeff (polyScale (Int.ofNat D) (polyScale (Int.ofNat m) F)) k := by
          rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale]
          simp only [Int.ofNat_eq_natCast]; push_cast; grind
        rw [h1, PolyEq.scale_congr (Int.ofNat D) heq k,
            ← polyMul_scale A (Int.ofNat D) B k,
            PolyEq.mul_right A hDB k,
            ← polyMul_assoc A (polyNegVar A) Q k]
      have hQ_ne : polyTrim Q ≠ [] := by
        intro hnil
        have h0 : PolyEq Q [] := fun k => (polyTrim_eq_nil_iff Q).mp hnil k
        have hk := hDB (polyDeg B)
        rw [polyCoeff_scale, polyCoeff_deg_eq_lead B hB_ne,
            PolyEq.mul_right (polyNegVar A) h0 (polyDeg B),
            polyMul_nil_right (polyNegVar A) (polyDeg B)] at hk
        exact Int.mul_ne_zero (int_ofNat_ne_zero hD1) (polyLead_ne_zero hB_ne) hk
      by_cases hdQ0 : polyDeg Q = 0
      · -- deg Q = 0: Q = [q0] with q0 ≠ 0 -> HasConjugateSplit F!
        have hq0_ne : polyCoeff Q 0 ≠ 0 := by
          have hlead := polyCoeff_deg_eq_lead Q hQ_ne
          rw [hdQ0] at hlead; rw [hlead]; exact polyLead_ne_zero hQ_ne
        have hQ_const : PolyEq Q [polyCoeff Q 0] := by
          intro k
          cases k with
          | zero => rfl
          | succ k' => rw [polyCoeff_gt_deg Q (k' + 1) (by omega)]; rfl
        apply hNoConj
        refine ⟨D * m, polyCoeff Q 0, A, Nat.mul_le_mul hD1 hm, hq0_ne, hdA1, ?_⟩
        apply PolyEq.trans hDmF
        apply PolyEq.trans (PolyEq.mul_right _ hQ_const)
        apply PolyEq.trans (polyMul_comm _ [polyCoeff Q 0])
        exact polyMul_const_left (polyCoeff Q 0) _
      · -- deg Q ≥ 1: both P = A * A(-u) and Q are even, factoring W!
        let P := polyMul A (polyNegVar A)
        have hP_ne : polyTrim P ≠ [] := (polyDeg_mul hA_ne hAneg_ne).1
        have hP_even_sym : PolyEq (polyNegVar P) P := by
          apply PolyEq.trans (polyNegVar_mul A (polyNegVar A))
          apply PolyEq.trans (PolyEq.mul_right (polyNegVar A) (polyNegVar_negVar A))
          exact polyMul_comm (polyNegVar A) A
        have hQ_even_sym : PolyEq (polyNegVar Q) Q := by
          apply polyMul_left_cancel hP_ne
          -- P * Q(-u) = P(-u) * Q(-u) = (P * Q)(-u) = ((D*m) • F)(-u) = (D*m) • F = P * Q!
          apply PolyEq.trans (PolyEq.mul_left (polyNegVar Q) (PolyEq.symm hP_even_sym))
          apply PolyEq.trans (PolyEq.symm (polyNegVar_mul P Q))
          apply PolyEq.trans (PolyEq.trans (polyNegVar_eq_comp _)
            (PolyEq.trans (polyComp_congr_left [0, -1] (PolyEq.symm hDmF))
              (PolyEq.symm (polyNegVar_eq_comp _))))
          apply PolyEq.trans (polyNegVar_scale (Int.ofNat (D * m)) F)
          exact PolyEq.trans
            (PolyEq.scale_congr (Int.ofNat (D * m)) (polyNegVar_spreadEven W))
            hDmF
        have hP_ev := even_coeffs_of_eq_negVar hP_even_sym
        have hQ_ev := even_coeffs_of_eq_negVar hQ_even_sym
        let P_half := polyExtractEven P
        let Q_half := polyExtractEven Q
        have hPh_ne : polyTrim P_half ≠ [] := by
          intro hnil
          have h0 : PolyEq P_half [] := fun k => (polyTrim_eq_nil_iff P_half).mp hnil k
          have hP0 : PolyEq P [] := by
            apply PolyEq.trans (PolyEq.symm (polySpreadEven_extractEven hP_ev))
            apply PolyEq.trans (polySpreadEven_eq_comp P_half)
            exact polyComp_congr_left [0, 0, 1] h0
          exact hP_ne (polyTrim_eq_of_PolyEq hP0)
        have hQh_ne : polyTrim Q_half ≠ [] := by
          intro hnil
          have h0 : PolyEq Q_half [] := fun k => (polyTrim_eq_nil_iff Q_half).mp hnil k
          have hQ0 : PolyEq Q [] := by
            apply PolyEq.trans (PolyEq.symm (polySpreadEven_extractEven hQ_ev))
            apply PolyEq.trans (polySpreadEven_eq_comp Q_half)
            exact polyComp_congr_left [0, 0, 1] h0
          exact hQ_ne (polyTrim_eq_of_PolyEq hQ0)
        have hdPh : 2 * polyDeg P_half = polyDeg P := by
          have := (polyDeg_spreadEven hPh_ne).2
          rw [polyDeg_eq_of_PolyEq (polySpreadEven_extractEven hP_ev)] at this
          exact this.symm
        have hdQh : 2 * polyDeg Q_half = polyDeg Q := by
          have := (polyDeg_spreadEven hQh_ne).2
          rw [polyDeg_eq_of_PolyEq (polySpreadEven_extractEven hQ_ev)] at this
          exact this.symm
        have hdP_pos : 2 ≤ polyDeg P := by
          dsimp [P]
          have h1 := (polyDeg_mul hA_ne hAneg_ne).2.1
          rw [polyDeg_negVar] at h1; omega
        have hdPh_pos : 1 ≤ polyDeg P_half := by omega
        have hdQ_pos : 1 ≤ polyDeg Q := by omega
        have hdQh_pos : 1 ≤ polyDeg Q_half := by omega
        apply hW.2 (D * m) P_half Q_half (Nat.mul_le_mul hD1 hm) hdPh_pos hdQh_pos
        apply PolyEq.symm
        apply PolyEq.trans (polyExtractEven_mul_spreadEven hP_ev hQ_ev)
        intro k
        rw [polyCoeff_extractEven, ← hDmF (2 * k), polyCoeff_scale,
            (polyCoeff_spreadEven W k).1, polyCoeff_scale]
    · -- Case 1: deg G ≥ 1! Since A and A(-u) are both Q-irreducible, deg QA = deg QB = 0!
      have hdG1 : 1 ≤ polyDeg g.G := by omega
      have hQA_ne : polyTrim g.QA ≠ [] := by
        intro hnil
        have h0 : PolyEq g.QA [] := fun k => (polyTrim_eq_nil_iff g.QA).mp hnil k
        have hk := g.divA (polyDeg A)
        rw [polyCoeff_scale, polyCoeff_deg_eq_lead A hA_ne,
            PolyEq.mul_right g.G h0 (polyDeg A),
            polyMul_nil_right g.G (polyDeg A)] at hk
        exact Int.mul_ne_zero (int_ofNat_ne_zero g.hmA) (polyLead_ne_zero hA_ne) hk
      have hQB_ne : polyTrim g.QB ≠ [] := by
        intro hnil
        have h0 : PolyEq g.QB [] := fun k => (polyTrim_eq_nil_iff g.QB).mp hnil k
        have hk := g.divB (polyDeg (polyNegVar A))
        rw [polyCoeff_scale, polyCoeff_deg_eq_lead (polyNegVar A) hAneg_ne,
            PolyEq.mul_right g.G h0 (polyDeg (polyNegVar A)),
            polyMul_nil_right g.G (polyDeg (polyNegVar A))] at hk
        exact Int.mul_ne_zero (int_ofNat_ne_zero g.hmB) (polyLead_ne_zero hAneg_ne) hk
      have hdQA0 : polyDeg g.QA = 0 := by
        by_contra hpos; exact hirrA.2 g.mA g.G g.QA g.hmA hdG1 (by omega) g.divA
      have hdQB0 : polyDeg g.QB = 0 := by
        by_contra hpos
        exact ((irreducible_negVar_iff A).mpr hirrA).2 g.mB g.G g.QB g.hmB hdG1 (by omega) g.divB
      let qA := polyCoeff g.QA 0
      let qB := polyCoeff g.QB 0
      have hqA_ne : qA ≠ 0 := by
        have hl := polyCoeff_deg_eq_lead g.QA hQA_ne; rw [hdQA0] at hl; dsimp [qA]; rw [hl]
        exact polyLead_ne_zero hQA_ne
      have hqB_ne : qB ≠ 0 := by
        have hl := polyCoeff_deg_eq_lead g.QB hQB_ne; rw [hdQB0] at hl; dsimp [qB]; rw [hl]
        exact polyLead_ne_zero hQB_ne
      have hQA_c : PolyEq g.QA [qA] := by
        intro k; cases k with | zero => rfl | succ k' => rw [polyCoeff_gt_deg g.QA (k' + 1) (by omega)]; rfl
      have hQB_c : PolyEq g.QB [qB] := by
        intro k; cases k with | zero => rfl | succ k' => rw [polyCoeff_gt_deg g.QB (k' + 1) (by omega)]; rfl
      -- (mA * qB) • A = (mB * qA) • A(-u)!
      let k1 : Int := Int.ofNat g.mA * qB
      let k2 : Int := Int.ofNat g.mB * qA
      have hk1_ne : k1 ≠ 0 := Int.mul_ne_zero (int_ofNat_ne_zero g.hmA) hqB_ne
      have hk12 : PolyEq (polyScale k1 A) (polyScale k2 (polyNegVar A)) := by
        intro k
        have h1 := g.divA k
        have h2 := g.divB k
        rw [PolyEq.mul_right g.G hQA_c k, polyMul_comm g.G [qA] k,
            polyMul_const_left qA g.G k, polyCoeff_scale, polyCoeff_scale] at h1
        rw [PolyEq.mul_right g.G hQB_c k, polyMul_comm g.G [qB] k,
            polyMul_const_left qB g.G k, polyCoeff_scale, polyCoeff_scale] at h2
        rw [polyCoeff_scale, polyCoeff_scale]
        have lhs_eq : k1 * polyCoeff A k =
            qB * (Int.ofNat g.mA * polyCoeff A k) := by dsimp [k1]; grind
        have rhs_eq : k2 * polyCoeff (polyNegVar A) k =
            qA * (Int.ofNat g.mB * polyCoeff (polyNegVar A) k) := by dsimp [k2]; grind
        rw [lhs_eq, h1, rhs_eq, h2]; grind
      -- Compare leading coefficients at dA = polyDeg A: k1 * lead A = k2 * (-1)^dA * lead A!
      let dA := polyDeg A
      have htop_rel : k1 = k2 * intPow (-1) dA := by
        have htop := hk12 dA
        rw [polyCoeff_scale, polyCoeff_scale,
            polyNegVar_eq_comp A dA,
            polyComp_monom_linear_eq_scalePow (-1) A dA,
            polyCoeff_scalePow,
            polyCoeff_deg_eq_lead A hA_ne] at htop
        have hlead_ne : polyLead A ≠ 0 := polyLead_ne_zero hA_ne
        apply Int.eq_of_mul_eq_mul_right hlead_ne
        have : (k2 * intPow (-1) dA) * polyLead A =
            k2 * (polyLead A * intPow (-1) dA) := by grind
        rw [this, ← htop]
      by_cases hdA_even : dA % 2 = 0
      · -- Subcase 1b: dA is EVEN -> (-1)^dA = 1 -> k1 = k2 -> A(-u) = A(u)!
        have hdA_2 : dA = 2 * (dA / 2) := by omega
        have hk1_eq_k2 : k1 = k2 := by
          rw [htop_rel, hdA_2, intPow_neg_one_even, Int.mul_one]
        have hA_even_sym : PolyEq (polyNegVar A) A := by
          intro k
          have hk := hk12 k
          rw [← hk1_eq_k2, polyCoeff_scale, polyCoeff_scale] at hk
          exact (Int.eq_of_mul_eq_mul_left hk1_ne hk).symm
        have hB_even_sym : PolyEq (polyNegVar B) B := by
          apply polyMul_left_cancel hA_ne
          apply PolyEq.trans (PolyEq.mul_left (polyNegVar B) (PolyEq.symm hA_even_sym))
          exact PolyEq.trans (PolyEq.symm heq_neg) heq
        have hA_ev := even_coeffs_of_eq_negVar hA_even_sym
        have hB_ev := even_coeffs_of_eq_negVar hB_even_sym
        let A_half := polyExtractEven A
        let B_half := polyExtractEven B
        have hAh_ne : polyTrim A_half ≠ [] := by
          intro hnil
          have h0 : PolyEq A_half [] := fun k => (polyTrim_eq_nil_iff A_half).mp hnil k
          have hA0' : PolyEq A [] := by
            apply PolyEq.trans (PolyEq.symm (polySpreadEven_extractEven hA_ev))
            apply PolyEq.trans (polySpreadEven_eq_comp A_half)
            exact polyComp_congr_left [0, 0, 1] h0
          exact hA_ne (polyTrim_eq_of_PolyEq hA0')
        have hBh_ne : polyTrim B_half ≠ [] := by
          intro hnil
          have h0 : PolyEq B_half [] := fun k => (polyTrim_eq_nil_iff B_half).mp hnil k
          have hB0' : PolyEq B [] := by
            apply PolyEq.trans (PolyEq.symm (polySpreadEven_extractEven hB_ev))
            apply PolyEq.trans (polySpreadEven_eq_comp B_half)
            exact polyComp_congr_left [0, 0, 1] h0
          exact hB_ne (polyTrim_eq_of_PolyEq hB0')
        have hdAh : 2 * polyDeg A_half = polyDeg A := by
          have := (polyDeg_spreadEven hAh_ne).2
          rw [polyDeg_eq_of_PolyEq (polySpreadEven_extractEven hA_ev)] at this
          exact this.symm
        have hdBh : 2 * polyDeg B_half = polyDeg B := by
          have := (polyDeg_spreadEven hBh_ne).2
          rw [polyDeg_eq_of_PolyEq (polySpreadEven_extractEven hB_ev)] at this
          exact this.symm
        apply hW.2 m A_half B_half hm (by omega) (by omega)
        apply PolyEq.symm
        apply PolyEq.trans (polyExtractEven_mul_spreadEven hA_ev hB_ev)
        intro k
        rw [polyCoeff_extractEven, ← heq (2 * k), polyCoeff_scale,
            (polyCoeff_spreadEven W k).1, polyCoeff_scale]
      · -- Subcase 1a: dA is ODD -> (-1)^dA = -1 -> k1 = -k2 -> A(0) = 0 -> W(0) = 0 -> W = [0, w1]!
        have hdA_odd : dA = 2 * (dA / 2) + 1 := by omega
        have hk1_neg : k1 = -k2 := by
          rw [htop_rel, hdA_odd, intPow_neg_one_odd]
          omega
        have hA0_zero : polyCoeff A 0 = 0 := by
          have h0 := hk12 0
          have hnegA0 : polyCoeff (polyNegVar A) 0 = polyCoeff A 0 := by
            cases A <;> rfl
          rw [hk1_neg, polyCoeff_scale, polyCoeff_scale, hnegA0] at h0
          have hk2_ne : k2 ≠ 0 := by intro hz; rw [hz] at hk1_neg; exact hk1_ne (by omega)
          have h2 : (2 * k2) * polyCoeff A 0 = 0 := by grind
          rcases Int.mul_eq_zero.mp h2 with h2k | ha0
          · exfalso; omega
          · exact ha0
        have hW0_zero : polyCoeff W 0 = 0 := by
          have hf0 := heq 0
          rw [polyCoeff_scale, (polyCoeff_spreadEven W 0).1, polyCoeff_mul] at hf0
          simp only [finSumInt, Nat.sub_zero, Int.zero_add, hA0_zero, Int.zero_mul] at hf0
          rcases Int.mul_eq_zero.mp hf0 with hm_z | hw_z
          · exact False.elim (int_ofNat_ne_zero hm hm_z)
          · exact hw_z
        let W_tail : IntPoly := W.tail
        have hW_fac : PolyEq (polyScale (Int.ofNat 1) W) (polyMul [0, 1] W_tail) := by
          cases hW_eq : W with
          | nil => exact False.elim (hW_ne (by simp [polyTrim, hW_eq]))
          | cons c cs =>
            have hc0 : c = 0 := by rw [← polyCoeff_cons_zero c cs, ← hW_eq]; exact hW0_zero
            have hWt_cs : W_tail = cs := by dsimp [W_tail]; rw [hW_eq]; rfl
            rw [hWt_cs]
            intro idx
            rw [polyCoeff_scale, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul,
                polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.zero_mul, Int.zero_add]
            cases idx with
            | zero => simp [hc0]
            | succ j =>
              simp only [polyCoeff_cons_succ]
              rw [polyMul_cons, polyCoeff_add, polyCoeff_scale, Int.one_mul]
              have hz : polyCoeff (0 :: polyMul [] cs) j = 0 := by cases j <;> rfl
              rw [hz, Int.add_zero]
        have hWt_ne : polyTrim W_tail ≠ [] := by
          intro hnil
          have h0 : PolyEq W_tail [] := fun k => (polyTrim_eq_nil_iff W_tail).mp hnil k
          have hk := hW_fac (polyDeg W)
          rw [polyCoeff_scale, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul,
              polyCoeff_deg_eq_lead W hW_ne,
              PolyEq.mul_right [0, 1] h0 (polyDeg W),
              polyMul_nil_right [0, 1] (polyDeg W)] at hk
          exact polyLead_ne_zero hW_ne hk
        have hdWt0 : polyDeg W_tail = 0 := by
          by_contra hpos
          exact hW.2 1 [0, 1] W_tail (Nat.le_refl 1) (by decide) (by omega) hW_fac
        have hdW1 : polyDeg W = 1 := by
          have hm_d := (polyDeg_mul (by decide : polyTrim [0, 1] ≠ []) hWt_ne).2.1
          have h1 : polyDeg [0, 1] = 1 := by decide
          have hsc : polyDeg (polyScale (Int.ofNat 1) W) = polyDeg W :=
            (polyDeg_scale_nonzero (by decide) hW_ne).2.1
          rw [← polyDeg_eq_of_PolyEq hW_fac, hsc, h1, hdWt0] at hm_d
          exact hm_d
        let w1 := polyCoeff W 1
        have hw1_ne : w1 ≠ 0 := by
          dsimp [w1]
          have hl := polyCoeff_deg_eq_lead W hW_ne
          rw [hdW1] at hl; rw [hl]; exact polyLead_ne_zero hW_ne
        apply hNoConj
        refine ⟨1, -w1, [0, 1], Nat.le_refl 1, by omega, by decide, ?_⟩
        intro k
        rw [polyCoeff_scale, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul, polyCoeff_scale]
        cases k with
        | zero =>
          change polyCoeff (polySpreadEven W) 0 = (-w1) * polyCoeff (polyMul [0, 1] (polyNegVar [0, 1])) 0
          rw [(polyCoeff_spreadEven W 0).1, hW0_zero]
          simp [polyNegVar, polyNegVarAux, polyMul, polyAdd, polyScale]
        | succ j1 =>
          cases j1 with
          | zero =>
            change polyCoeff (polySpreadEven W) 1 = (-w1) * polyCoeff (polyMul [0, 1] (polyNegVar [0, 1])) 1
            rw [(polyCoeff_spreadEven W 0).2]
            simp [polyNegVar, polyNegVarAux, polyMul, polyAdd, polyScale]
          | succ j2 =>
            cases j2 with
            | zero =>
              change polyCoeff (polySpreadEven W) 2 = (-w1) * polyCoeff (polyMul [0, 1] (polyNegVar [0, 1])) 2
              rw [(polyCoeff_spreadEven W 1).1]
              change w1 = (-w1) * (-1)
              omega
            | succ j3 =>
              have hF_gt : polyCoeff (polySpreadEven W) (j3 + 3) = 0 :=
                polyCoeff_gt_deg (polySpreadEven W) (j3 + 3) (by omega)
              change polyCoeff (polySpreadEven W) (j3 + 3) =
                     (-w1) * polyCoeff (polyMul [0, 1] (polyNegVar [0, 1])) (j3 + 3)
              rw [hF_gt]
              symm
              have h0 : polyCoeff (polyMul [0, 1] (polyNegVar [0, 1])) (j3 + 3) = 0 := by
                cases j3 <;> rfl
              rw [h0, Int.mul_zero]

end FermatPoly
