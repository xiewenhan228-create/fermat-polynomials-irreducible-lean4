module

public import FermatPoly.CubicFermat

@[expose] public section

/-!
# Dual Quartic Infinite Descent & Universal `n = 4` Irreducibility (`FermatPoly/QuarticDescent.lean`)

Establishes in pure core Lean 4 (`Init` only, zero custom axioms, zero `sorry`):
1. Primitive Pythagorean triple parametrization in `ℕ`;
2. Fermat's quartic infinite descent `A⁴ + B⁴ ≠ C²` (`A, B ≥ 1`), whence `X⁴ + Y⁴ ≠ Z⁴` (`X Y Z ≠ 0`)
   and `U⁴ ≠ 4 V⁴ + W²` (`U, V ≥ 1`);
3. Complete exclusion of rational points on Curve 4A (`2 (X⁴ - Y⁴) = Z²`, `X ≠ Y`) and
   Curve 4B (`(c² + 4 d²)(c² + 8 d²) = 2 m⁴`, `c, d ≥ 1`);
4. **Theorem 4 (Unconditional)**: `K_{a, 4}` is irreducible over `ℚ` for all `a = r / s ∈ ℚ \ {1, -1}`
   (including `a = 0`, cleanly isolating the unique reducible locus `a = ±1`).
-/

namespace FermatPoly

/-! ### Parity, Modular Squares, and Coprimality Helpers in `ℕ` -/

theorem isNatPrime_two : IsNatPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hpos : 1 ≤ d := by
    by_contra h0
    have hz : d = 0 := by omega
    obtain ⟨k, hk⟩ := hd
    rw [hz, Nat.zero_mul] at hk
    omega
  omega

theorem nat_sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hm := Nat.mul_mod n n 4
  rcases h with h0 | h1 | h2 | h3
  · rw [h0] at hm; omega
  · rw [h1] at hm; omega
  · rw [h2] at hm; omega
  · rw [h3] at hm; omega

theorem nat_odd_sq_mod8 {n : Nat} (hodd : n % 2 = 1) : (n * n) % 8 = 1 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have hm := Nat.mul_mod n n 8
  rcases h with h1 | h3 | h5 | h7
  · rw [h1] at hm; omega
  · rw [h3] at hm; omega
  · rw [h5] at hm; omega
  · rw [h7] at hm; omega

theorem nat_odd_pow4_mod8 {n : Nat} (hodd : n % 2 = 1) : ((n ^ 4) % 8) = 1 := by
  have hsq : (n * n) % 2 = 1 := by
    have := nat_odd_sq_mod8 hodd; omega
  have h8 := nat_odd_sq_mod8 hsq
  have hp4 : n ^ 4 = (n * n) * (n * n) := by grind
  rw [hp4]; exact h8

theorem nat_even_of_sq_even {n : Nat} (h : (n * n) % 2 = 0) : n % 2 = 0 := by
  by_contra hodd
  have h1 : n % 2 = 1 := by omega
  have := nat_odd_sq_mod8 h1
  omega

theorem nat_odd_of_sq_odd {n : Nat} (h : (n * n) % 2 = 1) : n % 2 = 1 := by
  by_contra hev
  have h0 : n % 2 = 0 := by omega
  have hm := Nat.mul_mod n n 2
  rw [h0] at hm; omega

theorem nat_lt_of_sq_lt_sq {a b : Nat} (h : a * a < b * b) : a < b := by
  by_contra hge
  have hle : b ≤ a := by omega
  have : b * b ≤ a * a := Nat.mul_le_mul hle hle
  omega

theorem nat_eq_of_sq_eq_sq {a b : Nat} (h : a * a = b * b) : a = b := by
  by_cases hlt : a < b
  · have : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  · by_cases hgt : b < a
    · have : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    · omega

theorem nat_two_sq_ne_sq : ∀ x y : Nat, 1 ≤ x → 2 * (x * x) ≠ y * y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hx1 heq
    have hy_ev : (y * y) % 2 = 0 := by rw [← heq]; omega
    have hy2 : y % 2 = 0 := nat_even_of_sq_even hy_ev
    obtain ⟨y1, rfl⟩ : ∃ y1, y = 2 * y1 := ⟨y / 2, by omega⟩
    have hx_ev : 2 * (y1 * y1) = x * x := by grind
    have hx2 : x % 2 = 0 := nat_even_of_sq_even (by rw [← hx_ev]; omega)
    obtain ⟨x1, hx1_eq⟩ : ∃ x1, x = 2 * x1 := ⟨x / 2, by omega⟩
    have hx1_pos : 1 ≤ x1 := by omega
    have hy1_eq : 2 * (x1 * x1) = y1 * y1 := by rw [hx1_eq] at hx_ev; grind
    exact ih x1 (by omega) y1 hx1_pos hy1_eq

theorem nat_coprime_of_no_common_prime {a b : Nat}
    (hno : ∀ p : Nat, IsNatPrime p → ¬ (p ∣ a ∧ p ∣ b)) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  by_cases hg0 : Nat.gcd a b = 0
  · have ha0 : a = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
    have hb0 : b = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg0
    subst ha0; subst hb0
    exact hno 2 isNatPrime_two ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · obtain ⟨p, hp, hpg⟩ := exists_prime_factor (Nat.gcd a b) (by omega)
    exact hno p hp ⟨Nat.dvd_trans hpg (Nat.gcd_dvd_left a b),
                    Nat.dvd_trans hpg (Nat.gcd_dvd_right a b)⟩

theorem nat_prime_dvd_of_dvd_sq {p n : Nat} (hp : IsNatPrime p) (hd : p ∣ n * n) : p ∣ n := by
  rcases prime_dvd_mul hp hd with h | h <;> exact h

theorem nat_prime_dvd_of_dvd_pow4 {p n : Nat} (hp : IsNatPrime p) (hd : p ∣ n ^ 4) : p ∣ n := by
  have hp4 : n ^ 4 = (n * n) * (n * n) := by grind
  rw [hp4] at hd
  exact nat_prime_dvd_of_dvd_sq hp (nat_prime_dvd_of_dvd_sq hp hd)

/-! ### Lemma 1: Primitive Pythagorean Triple Parametrization in `ℕ` -/

theorem pythagorean_parametrization {x y z : Nat}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hcop : Nat.Coprime x y)
    (hx_odd : x % 2 = 1) (hy_even : y % 2 = 0)
    (hpyth : x * x + y * y = z * z) :
    ∃ m n : Nat,
      1 ≤ n ∧ n < m ∧ Nat.Coprime m n ∧
      x = m * m - n * n ∧ y = 2 * m * n ∧ z = m * m + n * n := by
  have hz_odd : z % 2 = 1 := by
    apply nat_odd_of_sq_odd
    rw [← hpyth]
    have hm1 := Nat.mul_mod x x 2
    have hm2 := Nat.mul_mod y y 2
    rw [hx_odd] at hm1; rw [hy_even] at hm2
    omega
  have hxz_lt : x < z := nat_lt_of_sq_lt_sq (by have : 1 ≤ y * y := Nat.mul_le_mul hy1 hy1; omega)
  obtain ⟨y1, hy_eq⟩ : ∃ y1, y = 2 * y1 := ⟨y / 2, by omega⟩
  have hy1_pos : 1 ≤ y1 := by omega
  let u0 := (z + x) / 2
  let v0 := (z - x) / 2
  have hu0_2 : 2 * u0 = z + x := by dsimp [u0]; omega
  have hv0_2 : 2 * v0 = z - x := by dsimp [v0]; omega
  have hv0_pos : 1 ≤ v0 := by omega
  have hv0_lt : v0 < u0 := by omega
  have hz_uv : z = u0 + v0 := by omega
  have hx_uv : x = u0 - v0 := by omega
  have huv_prod : u0 * v0 = y1 * y1 := by
    have h4 : 4 * (u0 * v0) = 4 * (y1 * y1) := by
      calc
        4 * (u0 * v0) = (2 * u0) * (2 * v0) := by grind
        _ = (z + x) * (z - x) := by rw [hu0_2, hv0_2]
        _ = z * z - x * x := by
          have hzx : x ≤ z := by omega
          have : (z + x) * (z - x) + x * x = z * z := by
            obtain ⟨d, rfl⟩ : ∃ d, z = x + d := ⟨z - x, by omega⟩
            have hsub : x + d - x = d := by omega
            rw [hsub]; grind
          omega
        _ = y * y := by omega
        _ = 4 * (y1 * y1) := by rw [hy_eq]; grind
    omega
  have hcop_uv : Nat.Coprime u0 v0 := by
    apply nat_coprime_of_no_common_prime
    intro p hp ⟨hpu, hpv⟩
    obtain ⟨qu, hqu⟩ := hpu
    obtain ⟨qv, hqv⟩ := hpv
    have hpx : p ∣ x := ⟨qu - qv, by
      have hle : qv ≤ qu := by
        by_contra hgt; have : qu < qv := by omega
        have : p * qu < p * qv := Nat.mul_lt_mul_of_pos_left this (by have := hp.1; omega)
        omega
      rw [Nat.mul_sub_left_distrib, ← hqu, ← hqv]; omega⟩
    have hpz : p ∣ z := ⟨qu + qv, by rw [Nat.mul_add, ← hqu, ← hqv]; omega⟩
    have hpy2 : p ∣ y * y := by
      obtain ⟨qx, hqx⟩ := hpx
      obtain ⟨qz, hqz⟩ := hpz
      have hle : qx * qx ≤ qz * qz := by
        have hq_le : qx ≤ qz := by
          by_contra hgt
          have : p * qz < p * qx := Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
          omega
        exact Nat.mul_le_mul hq_le hq_le
      refine ⟨p * (qz * qz - qx * qx), ?_⟩
      have hy2_eq : y * y = z * z - x * x := by omega
      rw [hy2_eq, hqz, hqx]
      have : (p * qz) * (p * qz) = (p * p) * (qz * qz) := by grind
      have : (p * qx) * (p * qx) = (p * p) * (qx * qx) := by grind
      have hsub := Nat.mul_sub_left_distrib (p * p) (qz * qz) (qx * qx)
      grind
    have hpy : p ∣ y := nat_prime_dvd_of_dvd_sq hp hpy2
    have hpg : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
    rw [hcop] at hpg
    have := Nat.le_of_dvd (by decide) hpg
    have := hp.1; omega
  have huv_pow : u0 * v0 = y1 ^ 2 := by simpa [Nat.pow_two] using huv_prod
  obtain ⟨m, n, hm_sq, hn_sq⟩ :=
    IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_uv huv_pow
  have hm_eq : u0 = m * m := by simpa [Nat.pow_two] using hm_sq
  have hn_eq : v0 = n * n := by simpa [Nat.pow_two] using hn_sq
  have hn1 : 1 ≤ n := by
    by_contra h0; have hz : n = 0 := by omega
    subst hz; simp at hn_eq; omega
  have hnm : n < m := nat_lt_of_sq_lt_sq (by omega)
  have hcop_mn : Nat.Coprime m n := by
    apply nat_coprime_of_no_common_prime
    intro p hp ⟨⟨qm, hqm⟩, ⟨qn, hqn⟩⟩
    have hpu : p ∣ u0 := ⟨qm * m, by rw [hm_eq, hqm]; grind⟩
    have hpv : p ∣ v0 := ⟨qn * n, by rw [hn_eq, hqn]; grind⟩
    have hpg : p ∣ Nat.gcd u0 v0 := Nat.dvd_gcd hpu hpv
    rw [hcop_uv] at hpg
    have := Nat.le_of_dvd (by decide) hpg
    have := hp.1; omega
  have hy_mn : y = 2 * m * n := by
    have hy1_mn : y1 * y1 = (m * n) * (m * n) := by
      rw [← huv_prod, hm_eq, hn_eq]; grind
    have hy1_eq : y1 = m * n := nat_eq_of_sq_eq_sq hy1_mn
    rw [hy_eq, hy1_eq]; grind
  exact ⟨m, n, hn1, hnm, hcop_mn, by omega, hy_mn, by omega⟩

/-! ### Lemma 2: Fermat's Quartic Infinite Descent `A⁴ + B⁴ ≠ C²` -/

theorem fermat_x4_add_y4_ne_z2 :
    ∀ C A B : Nat, 1 ≤ A → 1 ≤ B → A ^ 4 + B ^ 4 ≠ C * C := by
  intro C
  induction C using Nat.strongRecOn with
  | ind C ih =>
    intro A B hA1 hB1 heq
    have hC_pos : 1 ≤ C := by
      by_contra h0; have hz : C = 0 := by omega
      subst hz; simp at heq
      have : 1 ≤ A ^ 4 := Nat.one_le_pow 4 A hA1
      omega
    by_cases hcommon : ∃ p : Nat, IsNatPrime p ∧ p ∣ A ∧ p ∣ B
    · -- Cancel common prime p from A, B and p² from C!
      obtain ⟨p, hp, ⟨A1, rfl⟩, ⟨B1, rfl⟩⟩ := hcommon
      have hp_pos : 1 ≤ p := by have := hp.1; omega
      have hA1_pos : 1 ≤ A1 := by
        by_contra h0
        have hz : A1 = 0 := by omega
        rw [hz, Nat.mul_zero] at hA1; omega
      have hB1_pos : 1 ≤ B1 := by
        by_contra h0
        have hz : B1 = 0 := by omega
        rw [hz, Nat.mul_zero] at hB1; omega
      have hp_C2 : p ∣ C * C := by
        rw [← heq]
        refine ⟨p ^ 3 * (A1 ^ 4 + B1 ^ 4), ?_⟩
        grind
      obtain ⟨C1, rfl⟩ := nat_prime_dvd_of_dvd_sq hp hp_C2
      have hcancel1 : p * (p * (A1 ^ 4 + B1 ^ 4)) = C1 * C1 := by
        have hmul : (p * p) * (p * (p * (A1 ^ 4 + B1 ^ 4))) = (p * p) * (C1 * C1) := by
          calc
            (p * p) * (p * (p * (A1 ^ 4 + B1 ^ 4))) = (p * A1) ^ 4 + (p * B1) ^ 4 := by grind
            _ = (p * C1) * (p * C1) := heq
            _ = (p * p) * (C1 * C1) := by grind
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hmul
      obtain ⟨C2, rfl⟩ := nat_prime_dvd_of_dvd_sq hp ⟨p * (A1 ^ 4 + B1 ^ 4), hcancel1.symm⟩
      have hcancel2 : A1 ^ 4 + B1 ^ 4 = C2 * C2 := by
        have hmul : (p * p) * (A1 ^ 4 + B1 ^ 4) = (p * p) * (C2 * C2) := by
          calc
            (p * p) * (A1 ^ 4 + B1 ^ 4) = p * (p * (A1 ^ 4 + B1 ^ 4)) := by grind
            _ = (p * C2) * (p * C2) := hcancel1
            _ = (p * p) * (C2 * C2) := by grind
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hmul
      have hC2_pos : 1 ≤ C2 := by
        by_contra h0
        have hz : C2 = 0 := by omega
        rw [hz, Nat.mul_zero, Nat.mul_zero] at hC_pos; omega
      have hC2_lt : C2 < p * (p * C2) := by
        have hp2 : 2 ≤ p := hp.1
        have h4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have : 1 * C2 < (p * p) * C2 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        grind
      exact ih C2 hC2_lt A1 B1 hA1_pos hB1_pos hcancel2
    · have hcop : Nat.Coprime A B :=
        nat_coprime_of_no_common_prime (fun p hp h => hcommon ⟨p, hp, h⟩)
      -- Cannot both be even (coprime), cannot both be odd (mod 4: 1 + 1 = 2 ∉ {0, 1})!
      have hnot_both_odd : ¬ (A % 2 = 1 ∧ B % 2 = 1) := by
        rintro ⟨hAo, hBo⟩
        have hA4 := nat_odd_pow4_mod8 hAo
        have hB4 := nat_odd_pow4_mod8 hBo
        have hmod4_lhs : (A ^ 4 + B ^ 4) % 4 = 2 := by omega
        rw [heq] at hmod4_lhs
        rcases nat_sq_mod4 C with h0 | h1 <;> omega
      have hnot_both_even : ¬ (A % 2 = 0 ∧ B % 2 = 0) := by
        rintro ⟨hAe, hBe⟩
        exact hcommon ⟨2, isNatPrime_two, ⟨A / 2, by omega⟩, ⟨B / 2, by omega⟩⟩
      -- Handle WLOG X odd, Y even by a local helper!
      have hwlog : ∀ X Y : Nat, 1 ≤ X → 1 ≤ Y → Nat.Coprime X Y →
          X % 2 = 1 → Y % 2 = 0 → X ^ 4 + Y ^ 4 = C * C → False := by
        intro X Y hX1 hY1 hcopXY hXo hYe hXY
        have hX2_pos : 1 ≤ X * X := Nat.mul_le_mul hX1 hX1
        have hY2_pos : 1 ≤ Y * Y := Nat.mul_le_mul hY1 hY1
        have hcop_sq : Nat.Coprime (X * X) (Y * Y) := by
          apply nat_coprime_of_no_common_prime
          intro p hp ⟨h1, h2⟩
          have hpX := nat_prime_dvd_of_dvd_sq hp h1
          have hpY := nat_prime_dvd_of_dvd_sq hp h2
          have hpg := Nat.dvd_gcd hpX hpY
          rw [hcopXY] at hpg
          have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
        have hX2_odd : (X * X) % 2 = 1 := by have := nat_odd_sq_mod8 hXo; omega
        have hY2_even : (Y * Y) % 2 = 0 := by
          have hm := Nat.mul_mod Y Y 2; rw [hYe] at hm; omega
        have hpyth1 : (X * X) * (X * X) + (Y * Y) * (Y * Y) = C * C := by
          have h1 : (X * X) * (X * X) = X ^ 4 := by grind
          have h2 : (Y * Y) * (Y * Y) = Y ^ 4 := by grind
          rw [h1, h2]; exact hXY
        obtain ⟨m, n, hn1, hnm, hcop_mn, hX2_mn, hY2_mn, hC_mn⟩ :=
          pythagorean_parametrization hX2_pos hY2_pos hcop_sq hX2_odd hY2_even hpyth1
        -- Show m is odd and n is even (since m² - n² = X² ≡ 1 mod 4)!
        have hX2_add : X * X + n * n = m * m := by
          have hle : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hn_even : n % 2 = 0 := by
          by_contra hn_odd
          have hno : n % 2 = 1 := by omega
          have hn2_8 := nat_odd_sq_mod8 hno
          have hX2_8 := nat_odd_sq_mod8 hXo
          have hm2_4 : (m * m) % 4 = 2 := by omega
          rcases nat_sq_mod4 m with h0 | h1 <;> omega
        have hcop_Xn : Nat.Coprime X n := by
          apply nat_coprime_of_no_common_prime
          intro p hp ⟨⟨qX, hqX⟩, ⟨qn, hqn⟩⟩
          have hpm2 : p ∣ m * m := by
            rw [← hX2_add, hqX, hqn]
            exact ⟨p * (qX * qX + qn * qn), by grind⟩
          have hpm := nat_prime_dvd_of_dvd_sq hp hpm2
          have hpg := Nat.dvd_gcd hpm ⟨qn, hqn⟩
          rw [hcop_mn] at hpg
          have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
        obtain ⟨u, v, hv1, hvu, hcop_uv, _, hn_uv, hm_uv⟩ :=
          pythagorean_parametrization hX1 hn1 hcop_Xn hXo hn_even hX2_add
        -- Now Y² = 2 m n = 4 u v (u² + v²), with Y = 2 Y1!
        obtain ⟨Y1, hY_eq⟩ : ∃ Y1, Y = 2 * Y1 := ⟨Y / 2, by omega⟩
        have hY1_sq : (u * v) * m = Y1 ^ 2 := by
          have h4 : 4 * ((u * v) * m) = 4 * (Y1 * Y1) := by
            calc
              4 * ((u * v) * m) = 2 * m * (2 * u * v) := by grind
              _ = 2 * m * n := by rw [← hn_uv]
              _ = Y * Y := hY2_mn.symm
              _ = 4 * (Y1 * Y1) := by rw [hY_eq]; grind
          have : (u * v) * m = Y1 * Y1 := by omega
          simpa [Nat.pow_two] using this
        have hcop_uvm : Nat.Coprime (u * v) m := by
          apply nat_coprime_of_no_common_prime
          intro p hp ⟨hpuv, hpm⟩
          rcases prime_dvd_mul hp hpuv with hpu | hpv
          · have ⟨qu, hqu⟩ := hpu
            have ⟨qm, hqm⟩ := hpm
            have hp_v2 : p ∣ v * v := by
              refine ⟨qm - qu * u, ?_⟩
              have hu2 : u * u = p * (qu * u) := by rw [hqu]; grind
              rw [Nat.mul_sub_left_distrib, ← hqm, ← hu2]
              omega
            have hpv := nat_prime_dvd_of_dvd_sq hp hp_v2
            have hpg := Nat.dvd_gcd hpu hpv
            rw [hcop_uv] at hpg
            have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
          · have ⟨qv, hqv⟩ := hpv
            have ⟨qm, hqm⟩ := hpm
            have hp_u2 : p ∣ u * u := by
              refine ⟨qm - qv * v, ?_⟩
              have hv2 : v * v = p * (qv * v) := by rw [hqv]; grind
              rw [Nat.mul_sub_left_distrib, ← hqm, ← hv2]
              omega
            have hpu := nat_prime_dvd_of_dvd_sq hp hp_u2
            have hpg := Nat.dvd_gcd hpu hpv
            rw [hcop_uv] at hpg
            have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
        obtain ⟨uv1, C1, huv_sq, hC1_sq⟩ :=
          IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_uvm hY1_sq
        obtain ⟨A1, B1, hA1_sq, hB1_sq⟩ :=
          IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_uv huv_sq
        have hA1_pos : 1 ≤ A1 := by
          by_contra h0; have hz : A1 = 0 := by omega
          subst hz; simp at hA1_sq; omega
        have hB1_pos : 1 ≤ B1 := by
          by_contra h0; have hz : B1 = 0 := by omega
          subst hz; simp at hB1_sq; omega
        have hC1_pos : 1 ≤ C1 := by
          by_contra h0; have hz : C1 = 0 := by omega
          subst hz; simp at hC1_sq; omega
        have hnew : A1 ^ 4 + B1 ^ 4 = C1 * C1 := by
          have hu_eq : u = A1 * A1 := by simpa [Nat.pow_two] using hA1_sq
          have hv_eq : v = B1 * B1 := by simpa [Nat.pow_two] using hB1_sq
          have hm_c1 : m = C1 * C1 := by simpa [Nat.pow_two] using hC1_sq
          rw [hm_c1, hu_eq, hv_eq] at hm_uv
          grind
        have hC1_lt : C1 < C := by
          have hm_c1 : m = C1 * C1 := by simpa [Nat.pow_two] using hC1_sq
          have h1 : C1 ≤ C1 * C1 := by
            have := Nat.mul_le_mul_left C1 hC1_pos; simpa using this
          have h2 : m < m * m + n * n := by
            have hm_ge2 : 2 ≤ m := by omega
            have : m * 1 < m * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            omega
          omega
        exact ih C1 hC1_lt A1 B1 hA1_pos hB1_pos hnew
      by_cases hAo : A % 2 = 1
      · have hBe : B % 2 = 0 := by
          by_contra hBo; exact hnot_both_odd ⟨hAo, by omega⟩
        exact hwlog A B hA1 hB1 hcop hAo hBe heq
      · have hAe : A % 2 = 0 := by omega
        have hBo : B % 2 = 1 := by
          by_contra hBe; exact hnot_both_even ⟨hAe, by omega⟩
        exact hwlog B A hB1 hA1 hcop.symm hBo hAe (by omega)

theorem int_quartic_fermat_no_solution {X Y Z : Int}
    (hX : X ≠ 0) (hY : Y ≠ 0) (_hZ : Z ≠ 0) :
    intPow X 4 + intPow Y 4 ≠ intPow Z 4 := by
  intro heq
  let A := X.natAbs
  let B := Y.natAbs
  let C := Z.natAbs * Z.natAbs
  have hA1 : 1 ≤ A := by have := Int.natAbs_ne_zero.mpr hX; omega
  have hB1 : 1 ≤ B := by have := Int.natAbs_ne_zero.mpr hY; omega
  have hpow4 : ∀ w : Int, intPow w 4 = Int.ofNat (w.natAbs ^ 4) := by
    intro w
    have hsq : w * w = Int.ofNat (w.natAbs * w.natAbs) := by
      cases w with
      | ofNat n => rfl
      | negSucc n =>
        change Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1))
        have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
        rw [hneg]
        simp only [Int.ofNat_eq_natCast]; push_cast; grind
    have h4 : intPow w 4 = (w * w) * (w * w) := by simp [intPow]; grind
    rw [h4, hsq]
    simp only [Int.ofNat_eq_natCast]; push_cast; grind
  rw [hpow4 X, hpow4 Y, hpow4 Z] at heq
  have hnat : A ^ 4 + B ^ 4 = C * C := by
    dsimp [A, B, C]
    have hZ4 : Z.natAbs ^ 4 = (Z.natAbs * Z.natAbs) * (Z.natAbs * Z.natAbs) := by grind
    rw [hZ4] at heq
    simp only [Int.ofNat_eq_natCast] at heq
    omega
  exact fermat_x4_add_y4_ne_z2 C A B hA1 hB1 hnat

/-! ### Lemma 3: `U⁴ ≠ 4 V⁴ + W²` (`U, V ≥ 1`) -/

theorem nat_u4_ne_4v4_add_w2 :
    ∀ U V W : Nat, 1 ≤ U → 1 ≤ V → U ^ 4 ≠ 4 * (V ^ 4) + W * W := by
  intro U
  induction U using Nat.strongRecOn with
  | ind U ih =>
    intro V W hU1 hV1 heq
    by_cases hW0 : W = 0
    · subst hW0
      simp only [Nat.mul_zero, Nat.add_zero] at heq
      have hsq : (U * U) * (U * U) = (2 * (V * V)) * (2 * (V * V)) := by grind
      have heq2 : 2 * (V * V) = U * U := (nat_eq_of_sq_eq_sq hsq).symm
      exact nat_two_sq_ne_sq V U hV1 heq2
    · have hW1 : 1 ≤ W := by omega
      by_cases hcommon : ∃ p : Nat, IsNatPrime p ∧ p ∣ U ∧ p ∣ V
      · obtain ⟨p, hp, ⟨U1, rfl⟩, ⟨V1, rfl⟩⟩ := hcommon
        have hU1_pos : 1 ≤ U1 := by
          by_contra h0
          have hz : U1 = 0 := by omega
          rw [hz, Nat.mul_zero] at hU1; omega
        have hV1_pos : 1 ≤ V1 := by
          by_contra h0
          have hz : V1 = 0 := by omega
          rw [hz, Nat.mul_zero] at hV1; omega
        have hp_W2 : p ∣ W * W := by
          have hw_eq : W * W = (p * U1) ^ 4 - 4 * ((p * V1) ^ 4) := by omega
          have hle : 4 * (V1 ^ 4) ≤ U1 ^ 4 := by
            by_contra hgt
            have : (p ^ 4) * (U1 ^ 4) < (p ^ 4) * (4 * (V1 ^ 4)) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by have := hp.1; omega))
            have h1 : (p * U1) ^ 4 = (p ^ 4) * (U1 ^ 4) := by grind
            have h2 : 4 * ((p * V1) ^ 4) = (p ^ 4) * (4 * (V1 ^ 4)) := by grind
            omega
          rw [hw_eq]
          have hsub : (p * U1) ^ 4 - 4 * ((p * V1) ^ 4) =
              (p ^ 4) * (U1 ^ 4 - 4 * (V1 ^ 4)) := by
            have h1 : (p * U1) ^ 4 = (p ^ 4) * (U1 ^ 4) := by grind
            have h2 : 4 * ((p * V1) ^ 4) = (p ^ 4) * (4 * (V1 ^ 4)) := by grind
            rw [h1, h2, ← Nat.mul_sub_left_distrib]
          rw [hsub]
          exact ⟨(p ^ 3) * (U1 ^ 4 - 4 * (V1 ^ 4)), by grind⟩
        obtain ⟨W1, rfl⟩ := nat_prime_dvd_of_dvd_sq hp hp_W2
        have hcancel1 : p * (p * (U1 ^ 4)) = p * (p * (4 * (V1 ^ 4))) + W1 * W1 := by
          have hmul : (p * p) * (p * (p * (U1 ^ 4))) =
              (p * p) * (p * (p * (4 * (V1 ^ 4))) + W1 * W1) := by
            calc
              (p * p) * (p * (p * (U1 ^ 4))) = (p * U1) ^ 4 := by grind
              _ = 4 * ((p * V1) ^ 4) + (p * W1) * (p * W1) := heq
              _ = (p * p) * (p * (p * (4 * (V1 ^ 4))) + W1 * W1) := by grind
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)) hmul
        have hp_W12 : p ∣ W1 * W1 := by
          have hle : 4 * (V1 ^ 4) ≤ U1 ^ 4 := by
            by_contra hgt
            have : p * (p * (U1 ^ 4)) < p * (p * (4 * (V1 ^ 4))) := by
              apply Nat.mul_lt_mul_of_pos_left _ (by have := hp.1; omega)
              exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
            omega
          refine ⟨p * (U1 ^ 4 - 4 * (V1 ^ 4)), ?_⟩
          have hsub : p * (p * (U1 ^ 4)) - p * (p * (4 * (V1 ^ 4))) =
              p * (p * (U1 ^ 4 - 4 * (V1 ^ 4))) := by
            rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
          omega
        obtain ⟨W2, rfl⟩ := nat_prime_dvd_of_dvd_sq hp hp_W12
        have hcancel2 : U1 ^ 4 = 4 * (V1 ^ 4) + W2 * W2 := by
          have hmul : (p * p) * (U1 ^ 4) = (p * p) * (4 * (V1 ^ 4) + W2 * W2) := by
            calc
              (p * p) * (U1 ^ 4) = p * (p * (U1 ^ 4)) := by grind
              _ = p * (p * (4 * (V1 ^ 4))) + (p * W2) * (p * W2) := hcancel1
              _ = (p * p) * (4 * (V1 ^ 4) + W2 * W2) := by grind
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)) hmul
        have hU1_lt : U1 < p * U1 := by
          have : 1 * U1 < p * U1 := Nat.mul_lt_mul_of_pos_right (hp.1) hU1_pos
          omega
        exact ih U1 hU1_lt V1 W2 hU1_pos hV1_pos hcancel2
      · have hcopUV : Nat.Coprime U V :=
          nat_coprime_of_no_common_prime (fun p hp h => hcommon ⟨p, hp, h⟩)
        -- Show U is odd! If U = 2 * U1, then V is odd, W = 2 * W1, 4 U1⁴ = V⁴ + W1², impossible mod 4!
        have hU_odd : U % 2 = 1 := by
          by_contra hUe
          have hU2 : U % 2 = 0 := by omega
          have hVo : V % 2 = 1 := by
            by_contra hVe
            exact hcommon ⟨2, isNatPrime_two, ⟨U / 2, by omega⟩, ⟨V / 2, by omega⟩⟩
          obtain ⟨U1, rfl⟩ : ∃ U1, U = 2 * U1 := ⟨U / 2, by omega⟩
          have hW_ev : (W * W) % 2 = 0 := by
            have : (2 * U1) ^ 4 = 16 * (U1 ^ 4) := by grind
            omega
          have hW2 : W % 2 = 0 := nat_even_of_sq_even hW_ev
          obtain ⟨W1, rfl⟩ : ∃ W1, W = 2 * W1 := ⟨W / 2, by omega⟩
          have hdiv4 : 4 * (U1 ^ 4) = V ^ 4 + W1 * W1 := by
            have : (2 * U1) ^ 4 = 16 * (U1 ^ 4) := by grind
            have : (2 * W1) * (2 * W1) = 4 * (W1 * W1) := by grind
            omega
          have hV4 := nat_odd_pow4_mod8 hVo
          rcases nat_sq_mod4 W1 with h0 | h1 <;> omega
        have hW_odd : W % 2 = 1 := by
          apply nat_odd_of_sq_odd
          have hU4 := nat_odd_pow4_mod8 hU_odd
          omega
        have hcop_W_2V2 : Nat.Coprime W (2 * (V * V)) := by
          apply nat_coprime_of_no_common_prime
          intro p hp ⟨hpW, hp2V⟩
          rcases prime_dvd_mul hp hp2V with hp2 | hpV2
          · have hp_le2 := Nat.le_of_dvd (by decide) hp2
            have hp_eq2 : p = 2 := by have := hp.1; omega
            subst hp_eq2
            obtain ⟨qW, hqW⟩ := hpW
            omega
          · have hpV := nat_prime_dvd_of_dvd_sq hp hpV2
            have ⟨qW, hqW⟩ := hpW
            have ⟨qV, hqV⟩ := hpV
            have hpU4 : p ∣ U ^ 4 := by
              rw [heq, hqV, hqW]
              exact ⟨4 * (p ^ 3) * (qV ^ 4) + p * (qW * qW), by grind⟩
            have hpU := nat_prime_dvd_of_dvd_pow4 hp hpU4
            have hpg := Nat.dvd_gcd hpU hpV
            rw [hcopUV] at hpg
            have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
        have h2V2_pos : 1 ≤ 2 * (V * V) := by have := Nat.mul_le_mul hV1 hV1; omega
        have hpyth : W * W + (2 * (V * V)) * (2 * (V * V)) = (U * U) * (U * U) := by
          have h1 : (U * U) * (U * U) = U ^ 4 := by grind
          have h2 : (2 * (V * V)) * (2 * (V * V)) = 4 * (V ^ 4) := by grind
          rw [h1, h2]; omega
        obtain ⟨m, n, hn1, _, hcop_mn, _, h2V2_mn, hU2_mn⟩ :=
          pythagorean_parametrization hW1 h2V2_pos hcop_W_2V2 hW_odd (by omega) hpyth
        have hmn_V2 : m * n = V ^ 2 := by
          have : 2 * (V * V) = 2 * (m * n) := by rw [h2V2_mn]; grind
          have : m * n = V * V := by omega
          simpa [Nat.pow_two] using this
        obtain ⟨A1, B1, hA1_sq, hB1_sq⟩ :=
          IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_mn hmn_V2
        have hA1_pos : 1 ≤ A1 := by
          by_contra h0
          have hz : A1 = 0 := by omega
          rw [hz] at hA1_sq; simp at hA1_sq; omega
        have hB1_pos : 1 ≤ B1 := by
          by_contra h0
          have hz : B1 = 0 := by omega
          rw [hz] at hB1_sq; simp at hB1_sq; omega
        have hferm : A1 ^ 4 + B1 ^ 4 = U * U := by
          have hm1 : m = A1 * A1 := by simpa [Nat.pow_two] using hA1_sq
          have hn1' : n = B1 * B1 := by simpa [Nat.pow_two] using hB1_sq
          rw [hm1, hn1'] at hU2_mn
          grind
        exact fermat_x4_add_y4_ne_z2 U A1 B1 hA1_pos hB1_pos hferm

/-! ### Lemma 4 (Curve 4A): `2 X⁴ ≠ 2 Y⁴ + Z²` (`X ≥ 1`, `X ≠ Y`) -/

theorem curve4A_no_nat_solution :
    ∀ X Y Z : Nat, 1 ≤ X → X ≠ Y → 2 * (X ^ 4) ≠ 2 * (Y ^ 4) + Z * Z := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    intro Y Z hX1 hXY heq
    by_cases hY0 : Y = 0
    · subst hY0
      simp only [Nat.zero_pow (by decide : 0 < 4), Nat.mul_zero, Nat.zero_add] at heq
      have hX2_pos : 1 ≤ X * X := Nat.mul_le_mul hX1 hX1
      have hsq : 2 * ((X * X) * (X * X)) = Z * Z := by
        have : (X * X) * (X * X) = X ^ 4 := by grind
        rw [this]; exact heq
      exact nat_two_sq_ne_sq (X * X) Z hX2_pos hsq
    · have hY1 : 1 ≤ Y := by omega
      have hYX_lt : Y < X := by
        by_contra hge
        have hle : X < Y := by omega
        have hpow : X ^ 4 < Y ^ 4 := by
          have h2 : X * X < Y * Y := Nat.mul_lt_mul_of_lt_of_lt hle hle
          have h4 : (X * X) * (X * X) < (Y * Y) * (Y * Y) := Nat.mul_lt_mul_of_lt_of_lt h2 h2
          grind
        omega
      by_cases hcommon : ∃ p : Nat, IsNatPrime p ∧ p ∣ X ∧ p ∣ Y
      · obtain ⟨p, hp, ⟨X1, rfl⟩, ⟨Y1, rfl⟩⟩ := hcommon
        have hX1_pos : 1 ≤ X1 := by
          by_contra h0
          have hz : X1 = 0 := by omega
          rw [hz, Nat.mul_zero] at hX1; omega
        have hXY1_ne : X1 ≠ Y1 := fun h => hXY (by rw [h])
        have hle4 : Y1 ^ 4 ≤ X1 ^ 4 := by
          have hle1 : Y1 ≤ X1 := by
            by_contra hgt
            have : p * X1 < p * Y1 := Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
            omega
          have hle2 := Nat.mul_le_mul hle1 hle1
          have hle3 := Nat.mul_le_mul hle2 hle2
          grind
        have hp_Z2 : p ∣ Z * Z := by
          have hz_eq : Z * Z = 2 * ((p * X1) ^ 4) - 2 * ((p * Y1) ^ 4) := by omega
          rw [hz_eq]
          have hsub : 2 * ((p * X1) ^ 4) - 2 * ((p * Y1) ^ 4) =
              (p ^ 4) * (2 * (X1 ^ 4 - Y1 ^ 4)) := by
            have h1 : 2 * ((p * X1) ^ 4) = (p ^ 4) * (2 * (X1 ^ 4)) := by grind
            have h2 : 2 * ((p * Y1) ^ 4) = (p ^ 4) * (2 * (Y1 ^ 4)) := by grind
            rw [h1, h2, ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
          rw [hsub]
          exact ⟨(p ^ 3) * (2 * (X1 ^ 4 - Y1 ^ 4)), by grind⟩
        obtain ⟨Z1, rfl⟩ := nat_prime_dvd_of_dvd_sq hp hp_Z2
        have hcancel1 : p * (p * (2 * (X1 ^ 4))) = p * (p * (2 * (Y1 ^ 4))) + Z1 * Z1 := by
          have hmul : (p * p) * (p * (p * (2 * (X1 ^ 4)))) =
              (p * p) * (p * (p * (2 * (Y1 ^ 4))) + Z1 * Z1) := by
            calc
              (p * p) * (p * (p * (2 * (X1 ^ 4)))) = 2 * ((p * X1) ^ 4) := by grind
              _ = 2 * ((p * Y1) ^ 4) + (p * Z1) * (p * Z1) := heq
              _ = (p * p) * (p * (p * (2 * (Y1 ^ 4))) + Z1 * Z1) := by grind
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)) hmul
        have hp_Z12 : p ∣ Z1 * Z1 := by
          refine ⟨p * (2 * (X1 ^ 4 - Y1 ^ 4)), ?_⟩
          have hsub : p * (p * (2 * (X1 ^ 4))) - p * (p * (2 * (Y1 ^ 4))) =
              p * (p * (2 * (X1 ^ 4 - Y1 ^ 4))) := by
            rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
          omega
        obtain ⟨Z2, rfl⟩ := nat_prime_dvd_of_dvd_sq hp hp_Z12
        have hcancel2 : 2 * (X1 ^ 4) = 2 * (Y1 ^ 4) + Z2 * Z2 := by
          have hmul : (p * p) * (2 * (X1 ^ 4)) = (p * p) * (2 * (Y1 ^ 4) + Z2 * Z2) := by
            calc
              (p * p) * (2 * (X1 ^ 4)) = p * (p * (2 * (X1 ^ 4))) := by grind
              _ = p * (p * (2 * (Y1 ^ 4))) + (p * Z2) * (p * Z2) := hcancel1
              _ = (p * p) * (2 * (Y1 ^ 4) + Z2 * Z2) := by grind
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)) hmul
        have hX1_lt : X1 < p * X1 := by
          have : 1 * X1 < p * X1 := Nat.mul_lt_mul_of_pos_right hp.1 hX1_pos
          omega
        exact ih X1 hX1_lt Y1 Z2 hX1_pos hXY1_ne hcancel2
      · have hcopXY : Nat.Coprime X Y :=
          nat_coprime_of_no_common_prime (fun p hp h => hcommon ⟨p, hp, h⟩)
        -- Z is even: Z = 2 W, so X⁴ - Y⁴ = 2 W², forcing X and Y to have the same parity -> both odd!
        have hZ_ev : Z % 2 = 0 := nat_even_of_sq_even (by omega)
        obtain ⟨W, rfl⟩ : ∃ W, Z = 2 * W := ⟨Z / 2, by omega⟩
        have hW_eq : X ^ 4 = Y ^ 4 + 2 * (W * W) := by
          have : (2 * W) * (2 * W) = 4 * (W * W) := by grind
          omega
        have hX_odd : X % 2 = 1 := by
          by_contra hXe
          have hX2 : X % 2 = 0 := by omega
          have hYo : Y % 2 = 1 := by
            by_contra hYe
            exact hcommon ⟨2, isNatPrime_two, ⟨X / 2, by omega⟩, ⟨Y / 2, by omega⟩⟩
          have hY4 := nat_odd_pow4_mod8 hYo
          obtain ⟨X1, rfl⟩ : ∃ X1, X = 2 * X1 := ⟨X / 2, by omega⟩
          have hX4 : (2 * X1) ^ 4 = 16 * (X1 ^ 4) := by grind
          omega
        have hY_odd : Y % 2 = 1 := by
          by_contra hYe
          have hY2 : Y % 2 = 0 := by omega
          have hX4 := nat_odd_pow4_mod8 hX_odd
          obtain ⟨Y1, rfl⟩ : ∃ Y1, Y = 2 * Y1 := ⟨Y / 2, by omega⟩
          have hY4 : (2 * Y1) ^ 4 = 16 * (Y1 ^ 4) := by grind
          omega
        have hX2_8 := nat_odd_sq_mod8 hX_odd
        have hY2_8 := nat_odd_sq_mod8 hY_odd
        -- X⁴ - Y⁴ ≡ 1 - 1 = 0 (mod 8), so 2 W² ≡ 0 (mod 8) -> W = 2 W1!
        have hW_ev : W % 2 = 0 := by
          apply nat_even_of_sq_even
          have hX4 := nat_odd_pow4_mod8 hX_odd
          have hY4 := nat_odd_pow4_mod8 hY_odd
          omega
        obtain ⟨W1, rfl⟩ : ∃ W1, W = 2 * W1 := ⟨W / 2, by omega⟩
        let A := (X * X - Y * Y) / 4
        let B := (X * X + Y * Y) / 2
        have hY2_lt_X2 : Y * Y < X * X := Nat.mul_lt_mul_of_lt_of_lt hYX_lt hYX_lt
        have h4A : 4 * A = X * X - Y * Y := by dsimp [A]; omega
        have h2B : 2 * B = X * X + Y * Y := by dsimp [B]; omega
        have hB_odd : B % 2 = 1 := by omega
        have hA_pos : 1 ≤ A := by omega
        have hB_pos : 1 ≤ B := by omega
        have hAB_W1 : A * B = W1 ^ 2 := by
          have h8 : 8 * (A * B) = 8 * (W1 * W1) := by
            calc
              8 * (A * B) = (4 * A) * (2 * B) := by grind
              _ = (X * X - Y * Y) * (X * X + Y * Y) := by rw [h4A, h2B]
              _ = X ^ 4 - Y ^ 4 := by
                obtain ⟨d, hd⟩ : ∃ d, X * X = Y * Y + d := ⟨X * X - Y * Y, by omega⟩
                have hsub : Y * Y + d - Y * Y = d := by omega
                have hx4 : X ^ 4 = (X * X) * (X * X) := by grind
                have hy4 : Y ^ 4 = (Y * Y) * (Y * Y) := by grind
                rw [hx4, hy4, hd, hsub]
                have hmul : d * (Y * Y + d + Y * Y) + (Y * Y) * (Y * Y) =
                    (Y * Y + d) * (Y * Y + d) := by grind
                omega
              _ = 8 * (W1 * W1) := by
                have : 2 * ((2 * W1) * (2 * W1)) = 8 * (W1 * W1) := by grind
                omega
          have : A * B = W1 * W1 := by omega
          simpa [Nat.pow_two] using this
        have hcopAB : Nat.Coprime A B := by
          apply nat_coprime_of_no_common_prime
          intro p hp ⟨⟨qA, hqA⟩, ⟨qB, hqB⟩⟩
          have hp_ne2 : p ≠ 2 := by
            intro h2; subst h2; omega
          have hp2_cop : Nat.Coprime p 2 := by
            apply prime_coprime_of_not_dvd hp
            intro hd
            have := Nat.le_of_dvd (by decide) hd
            have := hp.1; omega
          have hp_2X2 : p ∣ 2 * (X * X) := by
            have : 2 * (X * X) = 2 * B + 4 * A := by omega
            rw [this, hqB, hqA]
            exact ⟨2 * qB + 4 * qA, by grind⟩
          have hp_2Y2 : p ∣ 2 * (Y * Y) := by
            have : 2 * (Y * Y) = 2 * B - 4 * A := by omega
            have hle : 2 * qA ≤ qB := by
              by_contra hgt
              have : p * qB < p * (2 * qA) :=
                Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
              have : 2 * (p * qB) < 2 * (p * (2 * qA)) := by omega
              have h1 : 2 * B = 2 * (p * qB) := by rw [hqB]
              have h2 : 4 * A = 2 * (p * (2 * qA)) := by rw [hqA]; grind
              omega
            rw [this, hqB, hqA]
            have h1 : 2 * (p * qB) = p * (2 * qB) := by grind
            have h2 : 4 * (p * qA) = p * (4 * qA) := by grind
            rw [h1, h2, ← Nat.mul_sub_left_distrib]
            exact ⟨2 * qB - 4 * qA, rfl⟩
          have hpX := nat_prime_dvd_of_dvd_sq hp (Nat.Coprime.dvd_of_dvd_mul_left hp2_cop hp_2X2)
          have hpY := nat_prime_dvd_of_dvd_sq hp (Nat.Coprime.dvd_of_dvd_mul_left hp2_cop hp_2Y2)
          have hpg := Nat.dvd_gcd hpX hpY
          rw [hcopXY] at hpg
          have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
        obtain ⟨v, u, hv_sq, hu_sq⟩ :=
          IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcopAB hAB_W1
        have hv_eq : A = v * v := by simpa [Nat.pow_two] using hv_sq
        have hu_eq : B = u * u := by simpa [Nat.pow_two] using hu_sq
        have hu1 : 1 ≤ u := by
          by_contra h0
          have hz : u = 0 := by omega
          rw [hz, Nat.mul_zero] at hu_eq; omega
        have hv1 : 1 ≤ v := by
          by_contra h0
          have hz : v = 0 := by omega
          rw [hz, Nat.mul_zero] at hv_eq; omega
        have hX2_uv : X * X = u * u + 2 * (v * v) := by omega
        have hY2_uv : Y * Y + 2 * (v * v) = u * u := by omega
        have hu4_eq : u ^ 4 = 4 * (v ^ 4) + (X * Y) * (X * Y) := by grind
        exact nat_u4_ne_4v4_add_w2 u v (X * Y) hu1 hv1 hu4_eq

/-! ### Lemma 5 (Curve 4B): `(c² + 4 d²)(c² + 8 d²) ≠ 2 m⁴` (`c, d ≥ 1`) -/

theorem curve4B_no_nat_solution :
    ∀ s_cd c d m : Nat, c + d = s_cd → 1 ≤ c → 1 ≤ d →
      (c * c + 4 * (d * d)) * (c * c + 8 * (d * d)) ≠ 2 * (m ^ 4) := by
  intro s_cd
  induction s_cd using Nat.strongRecOn with
  | ind s_cd ih =>
    intro c d m hsum hc1 hd1 heq
    by_cases hcommon : ∃ p : Nat, IsNatPrime p ∧ p ∣ c ∧ p ∣ d
    · obtain ⟨p, hp, ⟨c1, rfl⟩, ⟨d1, rfl⟩⟩ := hcommon
      have hc1_pos : 1 ≤ c1 := by
        by_contra h0
        have hz : c1 = 0 := by omega
        rw [hz, Nat.mul_zero] at hc1; omega
      have hd1_pos : 1 ≤ d1 := by
        by_contra h0
        have hz : d1 = 0 := by omega
        rw [hz, Nat.mul_zero] at hd1; omega
      have hp_2m4 : p ∣ 2 * (m ^ 4) := by
        rw [← heq]
        exact ⟨p ^ 3 * ((c1 * c1 + 4 * (d1 * d1)) * (c1 * c1 + 8 * (d1 * d1))), by grind⟩
      have hpm : p ∣ m := by
        rcases prime_dvd_mul hp hp_2m4 with hp2 | hpm4
        · have hp_le2 := Nat.le_of_dvd (by decide) hp2
          have hp_eq2 : p = 2 := by have := hp.1; omega
          subst hp_eq2
          -- 16 divides LHS = 2 * m^4, so 2 divides m^4 -> 2 divides m!
          have h16 : 16 * ((c1 * c1 + 4 * (d1 * d1)) * (c1 * c1 + 8 * (d1 * d1))) = 2 * (m ^ 4) := by
            rw [← heq]; grind
          have h2_m4 : 2 ∣ m ^ 4 := ⟨4 * ((c1 * c1 + 4 * (d1 * d1)) * (c1 * c1 + 8 * (d1 * d1))), by omega⟩
          exact nat_prime_dvd_of_dvd_pow4 hp h2_m4
        · exact nat_prime_dvd_of_dvd_pow4 hp hpm4
      obtain ⟨m1, rfl⟩ := hpm
      have hcancel : (c1 * c1 + 4 * (d1 * d1)) * (c1 * c1 + 8 * (d1 * d1)) = 2 * (m1 ^ 4) := by
        have hmul : (p ^ 4) * ((c1 * c1 + 4 * (d1 * d1)) * (c1 * c1 + 8 * (d1 * d1))) =
            (p ^ 4) * (2 * (m1 ^ 4)) := by
          calc
            (p ^ 4) * ((c1 * c1 + 4 * (d1 * d1)) * (c1 * c1 + 8 * (d1 * d1))) =
                ((p * c1) * (p * c1) + 4 * ((p * d1) * (p * d1))) *
                ((p * c1) * (p * c1) + 8 * ((p * d1) * (p * d1))) := by grind
            _ = 2 * ((p * m1) ^ 4) := heq
            _ = (p ^ 4) * (2 * (m1 ^ 4)) := by grind
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by have := hp.1; omega)) hmul
      have hlt : c1 + d1 < s_cd := by
        rw [← hsum]
        have : 1 * (c1 + d1) < p * (c1 + d1) :=
          Nat.mul_lt_mul_of_pos_right hp.1 (by omega)
        grind
      exact ih (c1 + d1) hlt c1 d1 m1 rfl hc1_pos hd1_pos hcancel
    · have hcop : Nat.Coprime c d :=
        nat_coprime_of_no_common_prime (fun p hp h => hcommon ⟨p, hp, h⟩)
      -- c must be even (else LHS is odd, RHS is even)!
      have hc_ev : c % 2 = 0 := by
        by_contra hco
        have hc_odd : c % 2 = 1 := by omega
        have hc2 := nat_odd_sq_mod8 hc_odd
        have hlhs_odd : ((c * c + 4 * (d * d)) * (c * c + 8 * (d * d))) % 2 = 1 := by
          have hm := Nat.mul_mod (c * c + 4 * (d * d)) (c * c + 8 * (d * d)) 2
          have h1 : (c * c + 4 * (d * d)) % 2 = 1 := by omega
          have h2 : (c * c + 8 * (d * d)) % 2 = 1 := by omega
          rw [h1, h2] at hm; omega
        rw [heq] at hlhs_odd; omega
      have hd_odd : d % 2 = 1 := by
        by_contra hde
        exact hcommon ⟨2, isNatPrime_two, ⟨c / 2, by omega⟩, ⟨d / 2, by omega⟩⟩
      obtain ⟨c1, rfl⟩ : ∃ c1, c = 2 * c1 := ⟨c / 2, by omega⟩
      have hc1_pos : 1 ≤ c1 := by omega
      have h8_m4 : 8 * ((c1 * c1 + d * d) * (c1 * c1 + 2 * (d * d))) = m ^ 4 := by
        have : 16 * ((c1 * c1 + d * d) * (c1 * c1 + 2 * (d * d))) =
            ((2 * c1) * (2 * c1) + 4 * (d * d)) * ((2 * c1) * (2 * c1) + 8 * (d * d)) := by grind
        omega
      have hm_ev : 2 ∣ m := nat_prime_dvd_of_dvd_pow4
        isNatPrime_two
        ⟨4 * ((c1 * c1 + d * d) * (c1 * c1 + 2 * (d * d))), by omega⟩
      obtain ⟨m1, rfl⟩ := hm_ev
      have heq1 : (c1 * c1 + d * d) * (c1 * c1 + 2 * (d * d)) = 2 * (m1 ^ 4) := by
        have : (2 * m1) ^ 4 = 16 * (m1 ^ 4) := by grind
        omega
      have hcop_c1d : Nat.Coprime c1 d := by
        apply nat_coprime_of_no_common_prime
        intro p hp ⟨⟨qc, hqc⟩, hpd⟩
        exact hcommon ⟨p, hp, ⟨2 * qc, by rw [hqc]; grind⟩, hpd⟩
      -- Show c1 must ALSO be even! If c1 were odd: (c1²+d²)/2 * (c1²+2d²) = m1⁴ -> c1²+2d² = u⁴, impossible mod 8!
      have hc1_ev : c1 % 2 = 0 := by
        by_contra hc1o
        have hc1_odd : c1 % 2 = 1 := by omega
        have hc1_8 := nat_odd_sq_mod8 hc1_odd
        have hd_8 := nat_odd_sq_mod8 hd_odd
        let F1 := (c1 * c1 + d * d) / 2
        let F2 := c1 * c1 + 2 * (d * d)
        have h2F1 : 2 * F1 = c1 * c1 + d * d := by dsimp [F1]; omega
        have hF2_mod8 : F2 % 8 = 3 := by dsimp [F2]; omega
        have hprod1 : F1 * F2 = m1 ^ 4 := by
          have h2p : 2 * (F1 * F2) = 2 * (m1 ^ 4) := by
            calc
              2 * (F1 * F2) = (2 * F1) * F2 := by grind
              _ = (c1 * c1 + d * d) * (c1 * c1 + 2 * (d * d)) := by dsimp [F2]; rw [h2F1]
              _ = 2 * (m1 ^ 4) := heq1
          omega
        have hcopF : Nat.Coprime F1 F2 := by
          apply nat_coprime_of_no_common_prime
          intro p hp ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
          have hp_ne2 : p ≠ 2 := by intro h2; subst h2; omega
          have hp_d2 : p ∣ d * d := by
            have hsub : d * d = F2 - 2 * F1 := by dsimp [F2]; omega
            have hle : 2 * q1 ≤ q2 := by
              by_contra hgt
              have : p * q2 < p * (2 * q1) :=
                Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
              have h1 : 2 * F1 = p * (2 * q1) := by rw [h2F1]; rw [← h2F1, hq1]; grind
              omega
            rw [hsub, hq2]
            have h1 : 2 * F1 = p * (2 * q1) := by rw [hq1]; grind
            rw [h1, ← Nat.mul_sub_left_distrib]
            exact ⟨q2 - 2 * q1, rfl⟩
          have hpd := nat_prime_dvd_of_dvd_sq hp hp_d2
          obtain ⟨qd, hqd⟩ := hpd
          have hp_c12 : p ∣ c1 * c1 := by
            have hsub : c1 * c1 = F2 - 2 * (d * d) := by dsimp [F2]; omega
            have hle : 2 * p * (qd * qd) ≤ q2 := by
              by_contra hgt
              have : p * q2 < p * (2 * p * (qd * qd)) :=
                Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
              have hd2 : 2 * (d * d) = p * (2 * p * (qd * qd)) := by rw [hqd]; grind
              omega
            rw [hsub, hq2]
            have hd2 : 2 * (d * d) = p * (2 * p * (qd * qd)) := by rw [hqd]; grind
            rw [hd2, ← Nat.mul_sub_left_distrib]
            exact ⟨q2 - 2 * p * (qd * qd), rfl⟩
          have hpc1 := nat_prime_dvd_of_dvd_sq hp hp_c12
          have hpg := Nat.dvd_gcd hpc1 ⟨qd, hqd⟩
          rw [hcop_c1d] at hpg
          have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
        obtain ⟨v, u, _, hu4⟩ :=
          IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcopF hprod1
        have hu_odd : u % 2 = 1 := by
          by_contra hue
          have hu2 : u % 2 = 0 := by omega
          obtain ⟨u1, rfl⟩ : ∃ u1, u = 2 * u1 := ⟨u / 2, by omega⟩
          have : (2 * u1) ^ 4 = 16 * (u1 ^ 4) := by grind
          omega
        have hu4_8 := nat_odd_pow4_mod8 hu_odd
        rw [← hu4] at hu4_8
        omega
      obtain ⟨c2, rfl⟩ : ∃ c2, c1 = 2 * c2 := ⟨c1 / 2, by omega⟩
      have hc2_pos : 1 ≤ c2 := by omega
      have hcop_c2d : Nat.Coprime c2 d := by
        apply nat_coprime_of_no_common_prime
        intro p hp ⟨⟨qc, hqc⟩, hpd⟩
        exact hcommon ⟨p, hp, ⟨4 * qc, by rw [hqc]; grind⟩, hpd⟩
      let G1 := 4 * (c2 * c2) + d * d
      let G2 := 2 * (c2 * c2) + d * d
      have hG_prod : G1 * G2 = m1 ^ 4 := by
        have : (4 * (c2 * c2) + d * d) * (4 * (c2 * c2) + 2 * (d * d)) =
            2 * (G1 * G2) := by dsimp [G1, G2]; grind
        have h1 : (2 * c2) * (2 * c2) = 4 * (c2 * c2) := by grind
        rw [h1] at heq1
        omega
      have hcopG : Nat.Coprime G1 G2 := by
        apply nat_coprime_of_no_common_prime
        intro p hp ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
        have hp_ne2 : p ≠ 2 := by
          intro h2; subst h2
          have hd_8 := nat_odd_sq_mod8 hd_odd
          have : G2 % 2 = 1 := by dsimp [G2]; omega
          omega
        have hp2_cop : Nat.Coprime p 2 := by
          apply prime_coprime_of_not_dvd hp
          intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
        have hp_2c22 : p ∣ 2 * (c2 * c2) := by
          have hsub : 2 * (c2 * c2) = G1 - G2 := by dsimp [G1, G2]; omega
          have hle : q2 ≤ q1 := by
            by_contra hgt
            have : p * q1 < p * q2 :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
            omega
          rw [hsub, hq1, hq2, ← Nat.mul_sub_left_distrib]
          exact ⟨q1 - q2, rfl⟩
        have hpc2 := nat_prime_dvd_of_dvd_sq hp (Nat.Coprime.dvd_of_dvd_mul_left hp2_cop hp_2c22)
        obtain ⟨qc2, hqc2⟩ := hpc2
        have hp_d2 : p ∣ d * d := by
          have hsub : d * d = G2 - 2 * (c2 * c2) := by dsimp [G2]; omega
          have hle : 2 * p * (qc2 * qc2) ≤ q2 := by
            by_contra hgt
            have : p * q2 < p * (2 * p * (qc2 * qc2)) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
            have hc2_eq : 2 * (c2 * c2) = p * (2 * p * (qc2 * qc2)) := by rw [hqc2]; grind
            omega
          rw [hsub, hq2]
          have hc2_eq : 2 * (c2 * c2) = p * (2 * p * (qc2 * qc2)) := by rw [hqc2]; grind
          rw [hc2_eq, ← Nat.mul_sub_left_distrib]
          exact ⟨q2 - 2 * p * (qc2 * qc2), rfl⟩
        have hpd := nat_prime_dvd_of_dvd_sq hp hp_d2
        have hpg := Nat.dvd_gcd ⟨qc2, hqc2⟩ hpd
        rw [hcop_c2d] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      obtain ⟨u, v, hu4, hv4⟩ :=
        IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcopG hG_prod
      have hu1 : 1 ≤ u := by
        by_contra h0
        have hz : u = 0 := by omega
        rw [hz] at hu4; dsimp [G1] at hu4
        have hdd : 1 ≤ d * d := Nat.mul_le_mul hd1 hd1
        simp at hu4; omega
      have huv_ne : u ≠ v := by
        intro heq_uv
        rw [heq_uv, ← hv4] at hu4
        dsimp [G1, G2] at hu4
        have hcc : 1 ≤ c2 * c2 := Nat.mul_le_mul hc2_pos hc2_pos
        omega
      have h4A_eq : 2 * (u ^ 4) = 2 * (v ^ 4) + (2 * c2) * (2 * c2) := by
        rw [← hu4, ← hv4]
        dsimp [G1, G2]
        grind
      exact curve4A_no_nat_solution u v (2 * c2) hu1 huv_ne h4A_eq

/-! ### Centering Bridge & Proof of Theorem 4 (`n = 4`) -/

theorem evenCentered_comp_eq_fermatK (r : Int) (s n : Nat) :
    PolyEq (polyComp (evenCenteredPoly r s n) [-1, 2])
           (polyScale (intPow 2 n) (fermatKPoly r s n)) := by
  unfold evenCenteredPoly fermatKPoly
  apply PolyEq.trans (polyComp_add _ [intPow (2 * r) n] [-1, 2])
  have hconst : PolyEq (polyComp [intPow (2 * r) n] [-1, 2]) [intPow (2 * r) n] := by
    intro k
    change polyCoeff (polyAdd [intPow (2 * r) n] (polyMul [-1, 2] [])) k =
           polyCoeff [intPow (2 * r) n] k
    rw [polyCoeff_add, polyMul_nil_right [-1, 2] k, polyCoeff_nil, Int.add_zero]
  have hlin1 : PolyEq (polyComp [1, 1] [-1, 2]) (polyScale 2 [0, 1]) := by
    intro k
    cases k with
    | zero => simp [polyComp, polyAdd, polyMul, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyComp, polyAdd, polyMul, polyScale]
      | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
  have hlin2 : PolyEq (polyComp [1, -1] [-1, 2]) (polyScale 2 [1, -1]) := by
    intro k
    cases k with
    | zero => simp [polyComp, polyAdd, polyMul, polyScale]
    | succ j1 =>
      cases j1 with
      | zero => simp [polyComp, polyAdd, polyMul, polyScale]
      | succ j2 => simp [polyComp, polyAdd, polyMul, polyScale]
  have hpow_scale : ∀ (c : Int) (P : IntPoly) (m : Nat),
      PolyEq (polyPow (polyScale c P) m) (polyScale (intPow c m) (polyPow P m)) := by
    intro c P m
    induction m with
    | zero => intro k; simp [polyPow, intPow, polyScale]
    | succ m' ih =>
      unfold polyPow intPow
      apply PolyEq.trans (PolyEq.mul_right (polyScale c P) ih)
      apply PolyEq.trans (polyScale_mul c P _)
      apply PolyEq.trans (PolyEq.scale_congr c (polyMul_scale P (intPow c m') (polyPow P m')))
      intro k
      rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale]
      grind
  have hpow_congr : ∀ {A B : IntPoly}, PolyEq A B → ∀ m : Nat, PolyEq (polyPow A m) (polyPow B m) := by
    intro A B hab m
    induction m with
    | zero => exact PolyEq.refl _
    | succ m' ih =>
      unfold polyPow
      exact PolyEq.trans (PolyEq.mul_left _ hab) (PolyEq.mul_right B ih)
  have hmain : PolyEq
      (polyComp (polyScale (intPow (Int.ofNat s) n)
        (polyAdd (polyPow [1, 1] n) (polyPow [1, -1] n))) [-1, 2])
      (polyScale (intPow 2 n)
        (polyScale (intPow (Int.ofNat s) n)
          (polyAdd (polyPow [0, 1] n) (polyPow [1, -1] n)))) := by
    apply PolyEq.trans (polyComp_scale _ _ [-1, 2])
    apply PolyEq.trans (PolyEq.scale_congr _ (polyComp_add _ _ [-1, 2]))
    have hp1 : PolyEq (polyComp (polyPow [1, 1] n) [-1, 2])
        (polyScale (intPow 2 n) (polyPow [0, 1] n)) :=
      PolyEq.trans (polyComp_pow [1, 1] n [-1, 2])
        (PolyEq.trans (hpow_congr hlin1 n) (hpow_scale 2 [0, 1] n))
    have hp2 : PolyEq (polyComp (polyPow [1, -1] n) [-1, 2])
        (polyScale (intPow 2 n) (polyPow [1, -1] n)) :=
      PolyEq.trans (polyComp_pow [1, -1] n [-1, 2])
        (PolyEq.trans (hpow_congr hlin2 n) (hpow_scale 2 [1, -1] n))
    apply PolyEq.trans (PolyEq.scale_congr _ (PolyEq.add_congr hp1 hp2))
    intro k
    simp only [polyCoeff_scale, polyCoeff_add]
    grind
  apply PolyEq.trans (PolyEq.add_congr hmain hconst)
  intro k
  simp only [polyCoeff_add, polyCoeff_scale, intPow_mul 2 r n]
  cases k <;> simp <;> grind

theorem evenCentered_odd_coeffs_zero (r : Int) (s n : Nat) :
    ∀ k : Nat, polyCoeff (evenCenteredPoly r s n) (2 * k + 1) = 0 := by
  apply even_coeffs_of_eq_negVar
  unfold evenCenteredPoly
  -- (1 + (-u))^n + (1 - (-u))^n = (1 - u)^n + (1 + u)^n!
  have h1 : PolyEq (polyNegVar [1, 1]) [1, -1] := by
    intro k; cases k with | zero => rfl | succ j1 => cases j1 with | zero => rfl | succ _ => rfl
  have h2 : PolyEq (polyNegVar [1, -1]) [1, 1] := by
    intro k; cases k with | zero => rfl | succ j1 => cases j1 with | zero => rfl | succ _ => rfl
  have hneg_pow : ∀ (P : IntPoly) (m : Nat),
      PolyEq (polyNegVar (polyPow P m)) (polyPow (polyNegVar P) m) := by
    intro P m
    apply PolyEq.trans (polyNegVar_eq_comp (polyPow P m))
    apply PolyEq.trans (polyComp_pow P m [0, -1])
    induction m with
    | zero => exact PolyEq.refl _
    | succ m' ih =>
      unfold polyPow
      exact PolyEq.trans (PolyEq.mul_left _ (PolyEq.symm (polyNegVar_eq_comp P)))
        (PolyEq.mul_right _ ih)
  have hpow_congr : ∀ {A B : IntPoly}, PolyEq A B → ∀ m : Nat, PolyEq (polyPow A m) (polyPow B m) := by
    intro A B hab m
    induction m with
    | zero => exact PolyEq.refl _
    | succ m' ih =>
      unfold polyPow
      exact PolyEq.trans (PolyEq.mul_left _ hab) (PolyEq.mul_right B ih)
  have hneg_add : ∀ (A B : IntPoly),
      PolyEq (polyNegVar (polyAdd A B)) (polyAdd (polyNegVar A) (polyNegVar B)) := by
    intro A B
    apply PolyEq.trans (polyNegVar_eq_comp (polyAdd A B))
    apply PolyEq.trans (polyComp_add A B [0, -1])
    exact PolyEq.add_congr (PolyEq.symm (polyNegVar_eq_comp A)) (PolyEq.symm (polyNegVar_eq_comp B))
  apply PolyEq.trans (hneg_add _ [intPow (2 * r) n])
  apply PolyEq.add_congr
  · apply PolyEq.trans (polyNegVar_scale _ _)
    apply PolyEq.scale_congr
    apply PolyEq.trans (hneg_add _ _)
    apply PolyEq.trans (PolyEq.add_congr
      (PolyEq.trans (hneg_pow [1, 1] n) (hpow_congr h1 n))
      (PolyEq.trans (hneg_pow [1, -1] n) (hpow_congr h2 n)))
    exact polyAdd_comm _ _
  · intro k; cases k <;> rfl

theorem fermatK_irreducible_iff_capelli (r : Int) {s n : Nat} (_hs : 1 ≤ s) :
    IsIrreducibleQPoly (fermatKPoly r s n) ↔
    (IsIrreducibleQPoly (halfCenteredPoly r s n) ∧
     ¬ HasConjugateSplit (evenCenteredPoly r s n)) := by
  have h2n_ne : intPow 2 n ≠ 0 := intPow_ne_zero (by decide) n
  have h1 : IsIrreducibleQPoly (fermatKPoly r s n) ↔
      IsIrreducibleQPoly (evenCenteredPoly r s n) := by
    rw [← irreducible_scale_iff h2n_ne (fermatKPoly r s n),
        ← irreducible_polyEq_iff (evenCentered_comp_eq_fermatK r s n),
        irreducible_comp_linear_iff (by decide : (2 : Int) ≠ 0) (-1)]
  rw [h1]
  have hsp : PolyEq (polySpreadEven (halfCenteredPoly r s n)) (evenCenteredPoly r s n) :=
    polySpreadEven_extractEven (evenCentered_odd_coeffs_zero r s n)
  have hconj : HasConjugateSplit (polySpreadEven (halfCenteredPoly r s n)) ↔
      HasConjugateSplit (evenCenteredPoly r s n) := by
    unfold HasConjugateSplit
    constructor
    · rintro ⟨m1, m2, G, hm1, hm2, hdG, heq⟩
      exact ⟨m1, m2, G, hm1, hm2, hdG,
        PolyEq.trans (PolyEq.scale_congr (Int.ofNat m1) (PolyEq.symm hsp)) heq⟩
    · rintro ⟨m1, m2, G, hm1, hm2, hdG, heq⟩
      exact ⟨m1, m2, G, hm1, hm2, hdG,
        PolyEq.trans (PolyEq.scale_congr (Int.ofNat m1) hsp) heq⟩
  rw [← irreducible_polyEq_iff hsp, ← hconj]
  exact capelli_even_irreducible_iff (halfCenteredPoly r s n)

/-- **Theorem 4 (Unconditional)**: `K_{a, 4}` is irreducible over `ℚ` for all
    `a = r / s ∈ ℚ \ {1, -1}` (including `a = 0`). -/
theorem thm4_irreducible_deg_four {r : Int} {s : Nat} (hs : 1 ≤ s)
    (hr_pos1 : r ≠ Int.ofNat s) (hr_neg1 : r + Int.ofNat s ≠ 0) :
    IsIrreducibleQPoly (fermatKPoly r s 4) := by
  rw [fermatK_irreducible_iff_capelli r hs]
  let S := Int.ofNat s
  have hS_pos : 0 < S := by change 0 < (s : Int); omega
  let S4 := S * S * S * S
  let R4 := r * r * r * r
  have hS4_pos : 0 < S4 := Int.mul_pos (Int.mul_pos (Int.mul_pos hS_pos hS_pos) hS_pos) hS_pos
  have hr_abs_ne_s : r.natAbs ≠ s := by
    intro habs
    cases r with
    | ofNat rn =>
      change rn = s at habs; subst habs; exact hr_pos1 rfl
    | negSucc rn =>
      change rn + 1 = s at habs; subst habs
      apply hr_neg1
      change Int.negSucc rn + Int.ofNat (rn + 1) = 0
      simp only [Int.ofNat_eq_natCast]
      omega
  have hpow4_abs : ∀ z : Int, z * z * z * z = Int.ofNat (z.natAbs ^ 4) := by
    intro z
    have hsq : z * z = Int.ofNat (z.natAbs * z.natAbs) := by
      cases z with
      | ofNat n => rfl
      | negSucc n =>
        have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
        change Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1))
        rw [hneg]; simp only [Int.ofNat_eq_natCast]; push_cast; grind
    rw [show z * z * z * z = (z * z) * (z * z) by grind, hsq]
    simp only [Int.ofNat_eq_natCast]; push_cast; grind
  have hEven4 : PolyEq (evenCenteredPoly r s 4)
      [2 * S4 + 16 * R4, 0, 12 * S4, 0, 2 * S4] := by
    intro k
    dsimp [evenCenteredPoly, S4, R4, S]
    cases k with
    | zero => dsimp [polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
    | succ j1 =>
      cases j1 with
      | zero => dsimp [polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
      | succ j2 =>
        cases j2 with
        | zero => dsimp [polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
        | succ j3 =>
          cases j3 with
          | zero => dsimp [polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
          | succ j4 =>
            cases j4 with
            | zero => dsimp [polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
            | succ j5 => rfl
  have hHalf4 : PolyEq (halfCenteredPoly r s 4)
      [2 * S4 + 16 * R4, 12 * S4, 2 * S4] := by
    intro k
    unfold halfCenteredPoly
    rw [polyCoeff_extractEven, hEven4 (2 * k)]
    cases k with
    | zero => rfl
    | succ j1 =>
      cases j1 with
      | zero => rfl
      | succ j2 =>
        cases j2 with
        | zero => rfl
        | succ j3 =>
          have hgt : 4 < 2 * (j3 + 3) := by omega
          have h1 : polyCoeff [2 * S4 + 16 * R4, 0, 12 * S4, 0, 2 * S4] (2 * (j3 + 3)) = 0 := by
            obtain ⟨t, ht⟩ : ∃ t, 2 * (j3 + 3) = t + 5 := ⟨2 * (j3 + 3) - 5, by omega⟩
            rw [ht]; cases t <;> rfl
          rw [h1]
          cases j3 <;> rfl
  refine ⟨?_, ?_⟩
  · -- Part 1: Half-degree polynomial [2 S4 + 16 R4, 12 S4, 2 S4] is Q-irreducible (Curve 4A)!
    rw [irreducible_polyEq_iff hHalf4]
    apply quadratic_irreducible_of_no_hom_root (by omega)
    intro u v hv hzero
    have hv_abs_pos : 1 ≤ v.natAbs := by have := Int.natAbs_ne_zero.mpr hv; omega
    let X := s * v.natAbs
    let Y := r.natAbs * v.natAbs
    let wInt := S * S * v * (u + 3 * v)
    let Z0 := wInt.natAbs
    have hX_pos : 1 ≤ X := Nat.mul_le_mul hs hv_abs_pos
    have hXY_ne : X ≠ Y := by
      intro heq
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < v.natAbs) heq
      exact hr_abs_ne_s this.symm
    have hring : 8 * (S4 * (v * v * v * v)) =
        8 * (R4 * (v * v * v * v)) + wInt * wInt +
        4 * (v * v) * (2 * S4 * (u * u) + 12 * S4 * (u * v) + (2 * S4 + 16 * R4) * (v * v)) := by
      dsimp [wInt, S4]; grind
    rw [hzero, Int.mul_zero, Int.add_zero] at hring
    have hnat8 : 8 * (X ^ 4) = 8 * (Y ^ 4) + Z0 * Z0 := by
      have hX4_int : S4 * (v * v * v * v) = Int.ofNat (X ^ 4) := by
        dsimp [S4, S, X]
        rw [hpow4_abs v, hpow4_abs (s : Int)]
        have hs_abs : (s : Int).natAbs = s := rfl
        rw [hs_abs]
        simp only [Int.ofNat_eq_natCast]; push_cast; grind
      have hY4_int : R4 * (v * v * v * v) = Int.ofNat (Y ^ 4) := by
        dsimp [R4, Y]
        rw [hpow4_abs r, hpow4_abs v]
        simp only [Int.ofNat_eq_natCast]; push_cast; grind
      have hZ0_int : wInt * wInt = Int.ofNat (Z0 * Z0) := by
        dsimp [Z0]
        cases wInt with
        | ofNat n => rfl
        | negSucc n =>
          have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
          change Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1))
          rw [hneg]; simp only [Int.ofNat_eq_natCast]; push_cast; grind
      rw [hX4_int, hY4_int, hZ0_int] at hring
      simp only [Int.ofNat_eq_natCast] at hring
      omega
    have hZ0_ev : Z0 % 2 = 0 := nat_even_of_sq_even (by omega)
    obtain ⟨Z, hZ_eq⟩ : ∃ Z, Z0 = 2 * Z := ⟨Z0 / 2, by omega⟩
    have h4A : 2 * (X ^ 4) = 2 * (Y ^ 4) + Z * Z := by
      rw [hZ_eq] at hnat8
      have : (2 * Z) * (2 * Z) = 4 * (Z * Z) := by grind
      omega
    exact curve4A_no_nat_solution X Y Z hX_pos hXY_ne h4A
  · -- Part 2: No conjugate splitting m1 • E(u) = m2 • (G(u) G(-u)) (Curve 4B)!
    rintro ⟨m1, m2, G, hm1, hm2, hdG, heq_sp⟩
    have hGne : polyTrim G ≠ [] := by intro h; simp [polyDeg, h] at hdG
    have hGneg_ne : polyTrim (polyNegVar G) ≠ [] := by
      intro h
      have h1 := polyDeg_negVar G
      have h2 : polyDeg (polyNegVar G) = 0 := by simp [polyDeg, h]
      omega
    have hF4_deg : polyDeg (evenCenteredPoly r s 4) = 4 := by
      rw [polyDeg_eq_of_PolyEq hEven4]
      apply (polyDeg_eq_of_lead (d := 4) _ _).1
      · change 2 * S4 ≠ 0; omega
      · intro k hk
        obtain ⟨t, ht⟩ : ∃ t, k = t + 5 := ⟨k - 5, by omega⟩
        rw [ht]; cases t <;> rfl
    have hF4_ne : polyTrim (evenCenteredPoly r s 4) ≠ [] := by
      intro h; simp [polyDeg, h] at hF4_deg
    have hdG_eq2 : polyDeg G = 2 := by
      have hlhs : polyDeg (polyScale (Int.ofNat m1) (evenCenteredPoly r s 4)) = 4 := by
        rw [(polyDeg_scale_nonzero (int_ofNat_ne_zero hm1) hF4_ne).2.1, hF4_deg]
      have hmul_ne := (polyDeg_mul hGne hGneg_ne).1
      have hrhs : polyDeg (polyScale m2 (polyMul G (polyNegVar G))) = 2 * polyDeg G := by
        rw [(polyDeg_scale_nonzero hm2 hmul_ne).2.1,
            (polyDeg_mul hGne hGneg_ne).2.1, polyDeg_negVar]
        omega
      have heq_d := polyDeg_eq_of_PolyEq heq_sp
      omega
    let g0 := polyCoeff G 0
    let g1 := polyCoeff G 1
    let g2 := polyCoeff G 2
    have hg2_ne : g2 ≠ 0 := by
      dsimp [g2]; have hl := polyCoeff_deg_eq_lead G hGne; rw [hdG_eq2] at hl; rw [hl]
      exact polyLead_ne_zero hGne
    have hG_quad : PolyEq G [g0, g1, g2] := by
      intro k
      cases k with
      | zero => rfl
      | succ j1 =>
        cases j1 with
        | zero => rfl
        | succ j2 =>
          cases j2 with
          | zero => rfl
          | succ j3 =>
            rw [polyCoeff_gt_deg G (j3 + 3) (by omega)]
            cases j3 <;> rfl
    have hGG : PolyEq (polyMul G (polyNegVar G))
        [g0 * g0, 0, 2 * g0 * g2 - g1 * g1, 0, g2 * g2] := by
      have hnegG : PolyEq (polyNegVar G) [g0, -g1, g2] := by
        apply PolyEq.trans (polyNegVar_eq_comp G)
        apply PolyEq.trans (polyComp_congr_left [0, -1] hG_quad)
        intro k
        cases k with
        | zero => simp [polyComp, polyAdd, polyMul, polyScale]
        | succ j1 =>
          cases j1 with
          | zero => simp [polyComp, polyAdd, polyMul, polyScale]
          | succ j2 =>
            cases j2 with
            | zero => simp [polyComp, polyAdd, polyMul, polyScale]
            | succ j3 => cases j3 <;> simp [polyComp, polyAdd, polyMul, polyScale]
      apply PolyEq.trans (PolyEq.mul_left _ hG_quad)
      apply PolyEq.trans (PolyEq.mul_right _ hnegG)
      intro k
      cases k with
      | zero => simp [polyMul, polyAdd, polyScale]
      | succ j1 =>
        cases j1 with
        | zero => simp [polyMul, polyAdd, polyScale]; grind
        | succ j2 =>
          cases j2 with
          | zero => simp [polyMul, polyAdd, polyScale]; grind
          | succ j3 =>
            cases j3 with
            | zero => simp [polyMul, polyAdd, polyScale]; grind
            | succ j4 =>
              cases j4 with
              | zero => simp [polyMul, polyAdd, polyScale]
              | succ j5 => cases j5 <;> simp [polyMul, polyAdd, polyScale]
    have hsp_clean : PolyEq (polyScale (Int.ofNat m1) [2 * S4 + 16 * R4, 0, 12 * S4, 0, 2 * S4])
        (polyScale m2 [g0 * g0, 0, 2 * g0 * g2 - g1 * g1, 0, g2 * g2]) :=
      PolyEq.trans (PolyEq.scale_congr (Int.ofNat m1) (PolyEq.symm hEven4))
        (PolyEq.trans heq_sp (PolyEq.scale_congr m2 hGG))
    have hc0 := hsp_clean 0
    have hc2 := hsp_clean 2
    have hc4 := hsp_clean 4
    simp only [polyCoeff_scale] at hc0 hc2 hc4
    change Int.ofNat m1 * (2 * S4 + 16 * R4) = m2 * (g0 * g0) at hc0
    change Int.ofNat m1 * (12 * S4) = m2 * (2 * g0 * g2 - g1 * g1) at hc2
    change Int.ofNat m1 * (2 * S4) = m2 * (g2 * g2) at hc4
    -- Eliminate m1: m2 * (2 * g0 * g2 - g1² - 6 * g2²) = 0 -> 2 * g0 * g2 = g1² + 6 * g2²!
    have h_g0g2 : 2 * g0 * g2 = g1 * g1 + 6 * (g2 * g2) := by
      have hm2_lin : m2 * ((2 * g0 * g2) - (g1 * g1 + 6 * (g2 * g2))) = 0 := by grind
      rcases Int.mul_eq_zero.mp hm2_lin with hm2_z | hlin
      · exact False.elim (hm2 hm2_z)
      · omega
    -- Also (2 * S4 + 16 * R4) * g2² = (2 * S4) * g0²!
    have h_g0_sq : (S4 + 8 * R4) * (g2 * g2) = S4 * (g0 * g0) := by
      have hm12_ne : Int.ofNat m1 * m2 ≠ 0 := Int.mul_ne_zero (int_ofNat_ne_zero hm1) hm2
      apply Int.eq_of_mul_eq_mul_left hm12_ne
      have : (Int.ofNat m1 * m2) * ((S4 + 8 * R4) * (g2 * g2)) =
          (Int.ofNat m1 * m2) * (S4 * (g0 * g0)) := by
        have h1 : 2 * ((Int.ofNat m1 * m2) * ((S4 + 8 * R4) * (g2 * g2))) =
            (Int.ofNat m1 * (2 * S4 + 16 * R4)) * (m2 * (g2 * g2)) := by grind
        have h2 : 2 * ((Int.ofNat m1 * m2) * (S4 * (g0 * g0))) =
            (m2 * (g0 * g0)) * (Int.ofNat m1 * (2 * S4)) := by grind
        rw [hc0] at h1
        rw [hc4] at h2
        grind
      exact this
    -- Combine: S4 * (g1² + 4 * g2²) * (g1² + 8 * g2²) = 32 * R4 * g2⁴!
    have hcurve_int : S4 * (g1 * g1 + 4 * (g2 * g2)) * (g1 * g1 + 8 * (g2 * g2)) =
        32 * R4 * (g2 * g2 * g2 * g2) := by
      have h1 : 4 * ((S4 + 8 * R4) * (g2 * g2)) * (g2 * g2) =
          4 * (S4 * (g0 * g0)) * (g2 * g2) := by rw [h_g0_sq]
      have h2 : 4 * (S4 * (g0 * g0)) * (g2 * g2) = S4 * ((2 * g0 * g2) * (2 * g0 * g2)) := by grind
      rw [h2, h_g0g2] at h1
      grind
    by_cases hg1_zero : g1 = 0
    · -- g1 = 0 -> 32 * S4 * g2⁴ = 32 * R4 * g2⁴ -> S4 = R4 -> s⁴ = |r|⁴ -> s = |r|, contradiction!
      have hSR : S4 = R4 := by
        have hg24_ne : g2 * g2 * g2 * g2 ≠ 0 :=
          Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero hg2_ne hg2_ne) hg2_ne) hg2_ne
        have h32 : (32 * (g2 * g2 * g2 * g2)) * S4 = (32 * (g2 * g2 * g2 * g2)) * R4 := by
          rw [hg1_zero] at hcurve_int
          grind
        exact Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide) hg24_ne) h32
      have hnat_sr : s ^ 4 = r.natAbs ^ 4 := by
        dsimp [S4, R4, S] at hSR
        rw [hpow4_abs (s : Int), hpow4_abs r] at hSR
        have hs_abs : (s : Int).natAbs = s := rfl
        rw [hs_abs] at hSR
        exact Int.ofNat.inj hSR
      have hsq1 : (s * s) * (s * s) = (r.natAbs * r.natAbs) * (r.natAbs * r.natAbs) := by grind
      have hsq2 : s * s = r.natAbs * r.natAbs := nat_eq_of_sq_eq_sq hsq1
      exact hr_abs_ne_s (nat_eq_of_sq_eq_sq hsq2).symm
    · -- g1 ≠ 0 -> Curve 4B in Nat with c = s * |g1| ≥ 1, d = s * |g2| ≥ 1, m = 2 * |r| * |g2|!
      let c := s * g1.natAbs
      let d := s * g2.natAbs
      let mNat := 2 * r.natAbs * g2.natAbs
      have hc_pos : 1 ≤ c :=
        show 1 * 1 ≤ s * g1.natAbs from
          Nat.mul_le_mul hs (by have := Int.natAbs_ne_zero.mpr hg1_zero; omega)
      have hd_pos : 1 ≤ d :=
        show 1 * 1 ≤ s * g2.natAbs from
          Nat.mul_le_mul hs (by have := Int.natAbs_ne_zero.mpr hg2_ne; omega)
      have h4B_nat : (c * c + 4 * (d * d)) * (c * c + 8 * (d * d)) = 2 * (mNat ^ 4) := by
        have hsq_abs : ∀ z : Int, z * z = Int.ofNat (z.natAbs * z.natAbs) := by
          intro z
          cases z with
          | ofNat n => rfl
          | negSucc n =>
            have hneg : Int.negSucc n = - Int.ofNat (n + 1) := rfl
            change Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1))
            rw [hneg]; simp only [Int.ofNat_eq_natCast]; push_cast; grind
        have hm_S4 : (S * S * (g1 * g1) + 4 * (S * S * (g2 * g2))) *
            (S * S * (g1 * g1) + 8 * (S * S * (g2 * g2))) =
            32 * R4 * (g2 * g2 * g2 * g2) := by
          have : (S * S * (g1 * g1) + 4 * (S * S * (g2 * g2))) *
              (S * S * (g1 * g1) + 8 * (S * S * (g2 * g2))) =
              S4 * (g1 * g1 + 4 * (g2 * g2)) * (g1 * g1 + 8 * (g2 * g2)) := by
            dsimp [S4]; grind
          rw [this, hcurve_int]
        dsimp [R4, S] at hm_S4
        rw [hpow4_abs r, hpow4_abs g2, hsq_abs g1, hsq_abs g2] at hm_S4
        have hcast_eq : Int.ofNat ((c * c + 4 * (d * d)) * (c * c + 8 * (d * d))) =
            Int.ofNat (2 * (mNat ^ 4)) := by
          dsimp [c, d, mNat]
          simp only [Int.ofNat_eq_natCast] at hm_S4 ⊢
          push_cast
          grind
        exact Int.ofNat.inj hcast_eq
      exact curve4B_no_nat_solution (c + d) c d mNat rfl hc_pos hd_pos h4B_nat

end FermatPoly

