module

public import FermatPoly.Capelli

@[expose] public section

/-!
# Eisenstein-Integer Cubic Fermat Descent & Universal 
 = 2, 3 Irreducibility
(FermatPoly/CubicFermat.lean)

Establishes in pure core Lean 4 (Init only, zero custom axioms, zero sorry):
1. Euclidean ring arithmetic and UFD coprime power splitting in ℤ[ζ₃] and ℕ;
2. Gauss's cyclotomic infinite descent proving ξ³ + η³ + θ³ ≠ 0 for nonzero ξ, η, θ ∈ ℤ[ζ₃],
   and specializing to Euler's Cubic Fermat's Last Theorem X³ + Y³ + Z³ ≠ 0 over ℤ;
3. Exact definitions of ermatKPoly, scaledLPoly, evenCenteredPoly, halfCenteredPoly;
4. Universal ℚ-irreducibility of K_{a, 2} for all  ∈ ℚ (**Theorem 2**) and
   K_{a, 3} for all  ∈ ℚ \\ {0, -1} (**Theorem 3**).
-/

namespace FermatPoly

/-! ### Elementary Integer Order Helpers -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := by grind
    rw [← hm]; exact Int.mul_nonneg hn hn

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0

theorem int_sq_ge_of_ge {a x : Int} (ha : 0 ≤ a) (hx : a ≤ x) : a * a ≤ x * x :=
  Int.mul_le_mul hx hx ha (by omega)

theorem int_sq_ge_of_le_neg {a x : Int} (ha : 0 ≤ a) (hx : x ≤ -a) : a * a ≤ x * x := by
  have h1 : a ≤ -x := by omega
  have h2 : a * a ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 ha (by omega)
  have hm : (-x) * (-x) = x * x := by grind
  rwa [hm] at h2

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hx k) hx

theorem int_pow_ge_of_ge {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hpow_nn : 0 ≤ a ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha
    exact Int.mul_le_mul (int_pow_ge_of_ge ha hab k) hab ha (by
      have := int_pow_ge_of_ge ha hab k; omega)

/-- An Eisenstein integer `re + im * ω`, where `ω = ζ₃ = e^(2πi/3)` satisfies `ω² = -1 - ω`. -/
structure EInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace EInt

def ofInt (n : Int) : EInt := ⟨n, 0⟩

instance : OfNat EInt n := ⟨⟨Int.ofNat n, 0⟩⟩

def zero : EInt := ⟨0, 0⟩
def one  : EInt := ⟨1, 0⟩
def omega : EInt := ⟨0, 1⟩
def omega2 : EInt := ⟨-1, -1⟩
/-- The ramified prime `ρ = ω - ω² = 1 + 2ω = i√3`, satisfying `ρ² = -3` and `N(ρ) = 3`. -/
def rho : EInt := ⟨1, 2⟩

def add (x y : EInt) : EInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : EInt) : EInt := ⟨-x.re, -x.im⟩
def sub (x y : EInt) : EInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : EInt) : EInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

/-- Complex conjugation `conj(a + bω) = a + bω² = (a - b) - bω`. -/
def conj (x : EInt) : EInt := ⟨x.re - x.im, -x.im⟩

/-- Algebraic norm `N(a + bω) = |a + bω|² = a² - ab + b²`. -/
def norm (x : EInt) : Int := x.re * x.re - x.re * x.im + x.im * x.im

def epow (x : EInt) : Nat → EInt
  | 0 => 1
  | k + 1 => mul (epow x k) x

instance : Add EInt := ⟨add⟩
instance : Neg EInt := ⟨neg⟩
instance : Sub EInt := ⟨sub⟩
instance : Mul EInt := ⟨mul⟩
instance : Pow EInt Nat := ⟨epow⟩

@[ext]
theorem ext {x y : EInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : EInt).re = Int.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : EInt).im = 0 := rfl
@[simp] theorem zero_re : (0 : EInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : EInt).im = 0 := rfl
@[simp] theorem one_re  : (1 : EInt).re = 1 := rfl
@[simp] theorem one_im  : (1 : EInt).im = 0 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] theorem add_re (x y : EInt) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : EInt) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : EInt) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : EInt) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : EInt) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : EInt) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : EInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : EInt) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] theorem conj_re (x : EInt) : (conj x).re = x.re - x.im := rfl
@[simp] theorem conj_im (x : EInt) : (conj x).im = -x.im := rfl

@[simp] theorem pow_zero (x : EInt) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (x : EInt) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem one_mul (x : EInt) : 1 * x = x := by apply ext <;> simp
theorem mul_one (x : EInt) : x * 1 = x := by apply ext <;> simp <;> omega
theorem zero_mul (x : EInt) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero (x : EInt) : x * 0 = 0 := by apply ext <;> simp

theorem pow_one (x : EInt) : x ^ (1 : Nat) = x := by
  change (1 : EInt) * x = x
  exact one_mul x

theorem pow_two (x : EInt) : x ^ (2 : Nat) = x * x := by
  change ((1 : EInt) * x) * x = x * x
  rw [one_mul]

theorem pow_three (x : EInt) : x ^ (3 : Nat) = x * x * x := by
  change (((1 : EInt) * x) * x) * x = x * x * x
  rw [one_mul]

theorem pow_four (x : EInt) : x ^ (4 : Nat) = x * x * x * x := by
  change ((((1 : EInt) * x) * x) * x) * x = x * x * x * x
  rw [one_mul]

/-! ### Commutative Ring Identities -/

theorem add_comm (x y : EInt) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : EInt) : x + y + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add (x : EInt) : 0 + x = x := by apply ext <;> simp
theorem add_zero (x : EInt) : x + 0 = x := by apply ext <;> simp
theorem add_neg_cancel (x : EInt) : x + (-x) = 0 := by apply ext <;> simp <;> omega
theorem neg_add_cancel (x : EInt) : (-x) + x = 0 := by apply ext <;> simp <;> omega
theorem sub_eq_add_neg (x y : EInt) : x - y = x + (-y) := by apply ext <;> simp <;> omega
theorem sub_self (x : EInt) : x - x = 0 := by apply ext <;> simp

theorem mul_comm (x y : EInt) : x * y = y * x := by apply ext <;> simp <;> grind
theorem mul_assoc (x y z : EInt) : x * y * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem left_distrib (x y z : EInt) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind
theorem right_distrib (x y z : EInt) : (x + y) * z = x * z + y * z := by apply ext <;> simp <;> grind
theorem mul_sub (x y z : EInt) : x * (y - z) = x * y - x * z := by apply ext <;> simp <;> grind
theorem sub_mul (x y z : EInt) : (x - y) * z = x * z - y * z := by apply ext <;> simp <;> grind
theorem neg_mul (x y : EInt) : (-x) * y = -(x * y) := by apply ext <;> simp <;> grind
theorem mul_neg (x y : EInt) : x * (-y) = -(x * y) := by apply ext <;> simp <;> grind
theorem neg_neg (x : EInt) : -(-x) = x := by apply ext <;> simp

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by apply ext <;> simp
theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by apply ext <;> simp
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by apply ext <;> simp
theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by apply ext <;> simp
theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := congrArg EInt.re h

theorem ofInt_pow (a : Int) : ∀ k : Nat, ofInt (a ^ k) = (ofInt a) ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [Int.pow_succ, ofInt_mul, ofInt_pow a k, pow_succ]

theorem mul_pow (x y : EInt) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y k]
    apply ext <;> simp <;> grind

theorem pow_add (x : EInt) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add x m n, mul_assoc]

theorem pow_mul (x : EInt) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, pow_mul x m n]

theorem neg_one_mul (x : EInt) : ofInt (-1) * x = -x := by apply ext <;> simp <;> grind

theorem neg_pow_even (x : EInt) : ∀ k : Nat, (-x) ^ (2 * k) = x ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, pow_add (-x) (2 * k) 2, pow_add x (2 * k) 2, neg_pow_even x k, pow_two, pow_two]
    apply ext <;> simp <;> grind

theorem neg_pow_odd (x : EInt) : ∀ k : Nat, (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  intro k
  rw [pow_succ, neg_pow_even x k, pow_succ, mul_neg]

/-! ### Conjugation and Norm -/

theorem conj_add (x y : EInt) : conj (x + y) = conj x + conj y := by apply ext <;> simp <;> omega
theorem conj_sub (x y : EInt) : conj (x - y) = conj x - conj y := by apply ext <;> simp <;> omega
theorem conj_neg (x : EInt) : conj (-x) = -conj x := by apply ext <;> simp <;> omega
theorem conj_mul (x y : EInt) : conj (x * y) = conj x * conj y := by apply ext <;> simp <;> grind
theorem conj_conj (x : EInt) : conj (conj x) = x := by apply ext <;> simp <;> omega
theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by apply ext <;> simp

theorem conj_pow (x : EInt) : ∀ k : Nat, conj (x ^ k) = (conj x) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, conj_mul, conj_pow x k, pow_succ]

theorem mul_conj (x : EInt) : x * conj x = ofInt (norm x) := by
  apply ext <;> simp [norm] <;> grind

theorem conj_mul_self (x : EInt) : conj x * x = ofInt (norm x) := by
  rw [mul_comm, mul_conj]

theorem four_mul_norm (x : EInt) :
    4 * norm x = (2 * x.re - x.im) * (2 * x.re - x.im) + 3 * (x.im * x.im) := by
  unfold norm; grind

theorem norm_nonneg (x : EInt) : 0 ≤ norm x := by
  have h4 := four_mul_norm x
  have h1 := int_sq_nonneg (2 * x.re - x.im)
  have h2 := int_sq_nonneg x.im
  omega

theorem norm_eq_zero_iff (x : EInt) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm x
    have h1 := int_sq_nonneg (2 * x.re - x.im)
    have h2 := int_sq_nonneg x.im
    have him2 : x.im * x.im = 0 := by omega
    have him : x.im = 0 := int_sq_eq_zero him2
    have hre2 : (2 * x.re - x.im) * (2 * x.re - x.im) = 0 := by omega
    have h2re : 2 * x.re - x.im = 0 := int_sq_eq_zero hre2
    have hre : x.re = 0 := by omega
    exact ext hre him
  · rintro rfl; rfl

theorem norm_pos {x : EInt} (hx : x ≠ 0) : 0 < norm x := by
  have hnn := norm_nonneg x
  have hnz : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero_iff x).mp h0)
  omega

theorem norm_mul (x y : EInt) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; grind

theorem norm_neg (x : EInt) : norm (-x) = norm x := by
  unfold norm; simp; grind

theorem norm_conj (x : EInt) : norm (conj x) = norm x := by
  unfold norm; simp; grind

theorem norm_ofInt (n : Int) : norm (ofInt n) = n * n := by
  unfold norm; simp

theorem norm_pow (x : EInt) : ∀ k : Nat, norm (x ^ k) = (norm x) ^ k
  | 0 => by simp [norm]
  | k + 1 => by rw [pow_succ, norm_mul, norm_pow x k, Int.pow_succ]

theorem mul_eq_zero {x y : EInt} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact .inl ((norm_eq_zero_iff x).mp hx)
  · exact .inr ((norm_eq_zero_iff y).mp hy)

theorem mul_left_cancel {a x y : EInt} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hsub with h0 | h0
  · exact absurd h0 ha
  · apply ext
    · have : (x - y).re = 0 := congrArg EInt.re h0; simp at this; omega
    · have : (x - y).im = 0 := congrArg EInt.im h0; simp at this; omega

/-! ### Special Elements ω and ρ -/

theorem omega_sq : omega ^ (2 : Nat) = omega2 := by decide
theorem omega_cube : omega ^ (3 : Nat) = 1 := by decide
theorem cyclotomic_omega : 1 + omega + omega2 = 0 := by decide
theorem rho_eq : rho = omega - omega2 := by decide
theorem rho_sq : rho ^ (2 : Nat) = ofInt (-3) := by decide
theorem rho_pow_four : rho ^ (4 : Nat) = ofInt 9 := by decide
theorem norm_rho : norm rho = 3 := by decide
theorem conj_rho : conj rho = -rho := by decide

/-! ### Divisibility, Units, and Norm Gap (No Norm 2) -/

def DvdE (a b : EInt) : Prop := ∃ c : EInt, b = a * c

infix:50 " ∣ₑ " => DvdE

theorem dvdE_refl (a : EInt) : a ∣ₑ a := ⟨1, (mul_one a).symm⟩
theorem dvdE_zero (a : EInt) : a ∣ₑ 0 := ⟨0, (mul_zero a).symm⟩

theorem dvdE_trans {a b c : EInt} (h1 : a ∣ₑ b) (h2 : b ∣ₑ c) : a ∣ₑ c := by
  rcases h1 with ⟨u, rfl⟩
  rcases h2 with ⟨v, rfl⟩
  exact ⟨u * v, mul_assoc a u v⟩

theorem dvdE_add {a x y : EInt} (hx : a ∣ₑ x) (hy : a ∣ₑ y) : a ∣ₑ (x + y) := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨u + v, (left_distrib a u v).symm⟩

theorem dvdE_neg {a x : EInt} (hx : a ∣ₑ x) : a ∣ₑ (-x) := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨-u, (mul_neg a u).symm⟩

theorem dvdE_sub {a x y : EInt} (hx : a ∣ₑ x) (hy : a ∣ₑ y) : a ∣ₑ (x - y) := by
  rw [sub_eq_add_neg]; exact dvdE_add hx (dvdE_neg hy)

theorem dvdE_mul_right {a b : EInt} (c : EInt) (h : a ∣ₑ b) : a ∣ₑ (b * c) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u * c, mul_assoc a u c⟩

theorem dvdE_mul_left {a b : EInt} (c : EInt) (h : a ∣ₑ b) : a ∣ₑ (c * b) := by
  rw [mul_comm]; exact dvdE_mul_right c h

theorem norm_dvd_of_dvdE {a b : EInt} (h : a ∣ₑ b) : norm a ∣ norm b := by
  rcases h with ⟨c, rfl⟩
  exact ⟨norm c, norm_mul a c⟩

def IsUnitE (u : EInt) : Prop := ∃ v : EInt, u * v = 1

theorem isUnitE_iff_norm_eq_one (u : EInt) : IsUnitE u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, huv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, huv]; rfl
    have h1 := norm_nonneg u
    have h2 := norm_nonneg v
    have hle1 : norm u ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ norm u := by omega
      have hv1 : 1 ≤ norm v := by
        by_contra hv0
        have h0 : norm v = 0 := by omega
        rw [h0] at hn; omega
      have hprod : 2 * 1 ≤ norm u * norm v := Int.mul_le_mul hge2 hv1 (by decide) (by omega)
      omega
    have hne0 : norm u ≠ 0 := by
      intro h0; rw [h0] at hn; simp at hn
    omega
  · intro hn
    exact ⟨conj u, by rw [mul_conj, hn]; rfl⟩

theorem isUnitE_mul {u v : EInt} (hu : IsUnitE u) (hv : IsUnitE v) : IsUnitE (u * v) := by
  rw [isUnitE_iff_norm_eq_one] at *
  rw [norm_mul, hu, hv]; rfl

theorem isUnitE_of_mul_isUnitE_left {u v : EInt} (h : IsUnitE (u * v)) : IsUnitE u := by
  rcases h with ⟨w, hw⟩
  exact ⟨v * w, by rw [← mul_assoc, hw]⟩

theorem isUnitE_pow {u : EInt} (hu : IsUnitE u) : ∀ k : Nat, IsUnitE (u ^ k)
  | 0 => ⟨1, rfl⟩
  | k + 1 => isUnitE_mul (isUnitE_pow hu k) hu

private theorem int_sq_le_two_cases {y : Int} (h : y * y ≤ 2) :
    y = -1 ∨ y = 0 ∨ y = 1 := by
  by_contra hc
  have h2 : 2 ≤ y ∨ y ≤ -2 := by omega
  rcases h2 with hge | hle
  · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) hge; omega
  · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) hle; omega

private theorem int_sq_ne_five_eight (s : Int) : s * s ≠ 5 ∧ s * s ≠ 8 := by
  by_cases h3 : 3 ≤ s
  · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 3) h3; omega
  · by_cases hm3 : s ≤ -3
    · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 3) hm3; omega
    · have : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exhaustive classification of the 6 units of `Z[ζ₃]`. -/
theorem unit_cases {u : EInt} (hu : IsUnitE u) :
    u = 1 ∨ u = -1 ∨ u = omega ∨ u = -omega ∨ u = omega2 ∨ u = -omega2 := by
  have hn : norm u = 1 := (isUnitE_iff_norm_eq_one u).mp hu
  have h4 := four_mul_norm u
  rw [hn] at h4
  have h1 := int_sq_nonneg (2 * u.re - u.im)
  have him_sq : u.im * u.im ≤ 2 := by omega
  have him_cases := int_sq_le_two_cases him_sq
  rcases u with ⟨a, b⟩
  simp at h4 him_cases
  rcases him_cases with rfl | rfl | rfl
  · have hs : (2 * a + 1) * (2 * a + 1) ≤ 2 := by
      have : (2 * a - -1) = 2 * a + 1 := by omega
      rw [this] at h4; omega
    rcases int_sq_le_two_cases hs with h | h | h
    · have : a = -1 := by omega
      subst this; exact .inr (.inr (.inr (.inr (.inl rfl))))
    · omega
    · have : a = 0 := by omega
      subst this; exact .inr (.inr (.inr (.inl rfl)))
  · have hs : a * a ≤ 2 := by
      have : (2 * a - 0) * (2 * a - 0) = 4 * (a * a) := by grind
      rw [this] at h4; omega
    rcases int_sq_le_two_cases hs with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · omega
    · exact .inl rfl
  · have hs : (2 * a - 1) * (2 * a - 1) ≤ 2 := by omega
    rcases int_sq_le_two_cases hs with h | h | h
    · have : a = 0 := by omega
      subst this; exact .inr (.inr (.inl rfl))
    · omega
    · have : a = 1 := by omega
      subst this; exact .inr (.inr (.inr (.inr (.inr rfl))))

theorem norm_ne_two (z : EInt) : norm z ≠ 2 := by
  intro h
  have h4 := four_mul_norm z
  rw [h] at h4
  have h1 := int_sq_nonneg (2 * z.re - z.im)
  have him_sq : z.im * z.im ≤ 2 := by omega
  rcases int_sq_le_two_cases him_sq with hb | hb | hb
  · rw [hb] at h4
    have := (int_sq_ne_five_eight (2 * z.re - -1)).1
    omega
  · rw [hb] at h4
    have := (int_sq_ne_five_eight (2 * z.re - 0)).2
    omega
  · rw [hb] at h4
    have := (int_sq_ne_five_eight (2 * z.re - 1)).1
    omega

theorem norm_ge_three_of_nonunit {z : EInt} (hz : z ≠ 0) (hnu : ¬IsUnitE z) :
    3 ≤ norm z := by
  have hp := norm_pos hz
  have hne1 : norm z ≠ 1 := fun h1 => hnu ((isUnitE_iff_norm_eq_one z).mpr h1)
  have hne2 : norm z ≠ 2 := norm_ne_two z
  omega

/-! ### Euclidean Division and Extended GCD (Bézout) in Z[ζ₃] -/

def quo (a b : EInt) : EInt :=
  let n := norm b
  if n = 0 then 0
  else ⟨(a * conj b).re / n, (a * conj b).im / n⟩

def rem (a b : EInt) : EInt := a - b * quo a b

theorem quo_add_rem (a b : EInt) : b * quo a b + rem a b = a := by
  unfold rem; apply ext <;> simp <;> omega

theorem norm_rem_lt (a b : EInt) (hb : b ≠ 0) : norm (rem a b) < norm b := by
  have hn_pos : 0 < norm b := norm_pos hb
  have hn_ne : norm b ≠ 0 := by omega
  let N := norm b
  let u := a * conj b
  have hprod : rem a b * conj b = ⟨u.re % N, u.im % N⟩ := by
    have hrem_mul : rem a b * conj b = u - (b * conj b) * quo a b := by
      unfold rem
      have : (a - b * quo a b) * conj b = a * conj b - (b * conj b) * quo a b := by
        apply ext <;> simp <;> grind
      exact this
    rw [hrem_mul, mul_conj]
    unfold quo
    simp [hn_ne]
    have hN1 := Int.mul_ediv_add_emod (a * conj b).re (norm b)
    have hN2 := Int.mul_ediv_add_emod (a * conj b).im (norm b)
    apply ext <;> simp [u, N] at hN1 hN2 ⊢ <;> omega
  have hr1_lo : 0 ≤ u.re % N := Int.emod_nonneg u.re hn_ne
  have hr1_hi : u.re % N < N := Int.emod_lt_of_pos u.re hn_pos
  have hr2_lo : 0 ≤ u.im % N := Int.emod_nonneg u.im hn_ne
  have hr2_hi : u.im % N < N := Int.emod_lt_of_pos u.im hn_pos
  have hnorm_prod : norm (rem a b) * N < N * N := by
    have heq : norm (rem a b) * N = norm (rem a b * conj b) := by
      rw [norm_mul, norm_conj]
    rw [heq, hprod]
    unfold norm; simp
    by_cases hle : u.re % N ≤ u.im % N
    · have h1 : (u.re % N) * (u.re % N) ≤ (u.re % N) * (u.im % N) :=
        Int.mul_le_mul_of_nonneg_left hle hr1_lo
      have h2 : (u.im % N) * (u.im % N) ≤ (N - 1) * (N - 1) :=
        Int.mul_le_mul (by omega) (by omega) hr2_lo (by omega)
      have h3 : (N - 1) * (N - 1) < N * N := by
        have : N * N - (N - 1) * (N - 1) = 2 * N - 1 := by grind
        omega
      omega
    · have hle2 : u.im % N ≤ u.re % N := by omega
      have h1 : (u.im % N) * (u.im % N) ≤ (u.re % N) * (u.im % N) := by
        have := Int.mul_le_mul_of_nonneg_left hle2 hr2_lo
        have hc : (u.im % N) * (u.re % N) = (u.re % N) * (u.im % N) := by grind
        omega
      have h2 : (u.re % N) * (u.re % N) ≤ (N - 1) * (N - 1) :=
        Int.mul_le_mul (by omega) (by omega) hr1_lo (by omega)
      have h3 : (N - 1) * (N - 1) < N * N := by
        have : N * N - (N - 1) * (N - 1) = 2 * N - 1 := by grind
        omega
      omega
  by_contra hge
  have hge2 : norm b ≤ norm (rem a b) := by omega
  have hmul : N * N ≤ norm (rem a b) * N :=
    Int.mul_le_mul_of_nonneg_right hge2 (by omega)
  omega

/-- Existence of a Bézout GCD in `Z[ζ₃]`. -/
theorem exists_bezout_gcd (a b : EInt) :
    ∃ g u v : EInt, (g ∣ₑ a) ∧ (g ∣ₑ b) ∧ (u * a + v * b = g) := by
  have wf : ∀ n : Nat, ∀ a b : EInt, (norm b).toNat = n →
      ∃ g u v : EInt, (g ∣ₑ a) ∧ (g ∣ₑ b) ∧ (u * a + v * b = g) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hbn
      by_cases hb : b = 0
      · subst hb
        exact ⟨a, 1, 0, dvdE_refl a, dvdE_zero a, by rw [one_mul, zero_mul, add_zero]⟩
      · let r := rem a b
        let q := quo a b
        have hlt_int : norm r < norm b := norm_rem_lt a b hb
        have hr_nn := norm_nonneg r
        have hb_pos := norm_pos hb
        have hlt_nat : (norm r).toNat < n := by omega
        obtain ⟨g, u1, v1, hgb, hgr, hbez⟩ := ih (norm r).toNat hlt_nat b r rfl
        have hga : g ∣ₑ a := by
          rw [← quo_add_rem a b]
          exact dvdE_add (dvdE_mul_right q hgb) hgr
        refine ⟨g, v1, u1 - v1 * q, hga, hgb, ?_⟩
        rw [← hbez]
        have hrem_def : r = a - b * q := rfl
        rw [hrem_def]
        apply ext <;> simp <;> grind
  exact wf (norm b).toNat a b rfl

def IsCoprimeE (a b : EInt) : Prop := ∃ u v : EInt, u * a + v * b = 1

theorem isCoprimeE_symm {a b : EInt} (h : IsCoprimeE a b) : IsCoprimeE b a := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprimeE_iff_no_common_nonunit (a b : EInt) :
    IsCoprimeE a b ↔ ∀ d : EInt, (d ∣ₑ a) → (d ∣ₑ b) → IsUnitE d := by
  constructor
  · rintro ⟨u, v, huv⟩ d ⟨ca, rfl⟩ ⟨cb, rfl⟩
    refine ⟨u * ca + v * cb, ?_⟩
    have : d * (u * ca + v * cb) = u * (d * ca) + v * (d * cb) := by
      apply ext <;> simp <;> grind
    rw [this, huv]
  · intro hcommon
    obtain ⟨g, u, v, hga, hgb, hbez⟩ := exists_bezout_gcd a b
    obtain ⟨w, hgw⟩ := hcommon g hga hgb
    refine ⟨w * u, w * v, ?_⟩
    have : (w * u) * a + (w * v) * b = g * w := by
      rw [← hbez]; apply ext <;> simp <;> grind
    rw [this, hgw]

theorem euclid_dvdE {a b c : EInt} (hcop : IsCoprimeE a b) (hdvd : a ∣ₑ (b * c)) :
    a ∣ₑ c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hbc⟩
  refine ⟨u * c + v * k, ?_⟩
  have h1 : c = (u * a + v * b) * c := by rw [huv, one_mul]
  have h2 : (u * a + v * b) * c = a * (u * c) + (b * c) * v := by
    apply ext <;> simp <;> grind
  have h3 : a * (u * c) + (a * k) * v = a * (u * c + v * k) := by
    apply ext <;> simp <;> grind
  calc
    c = (u * a + v * b) * c := h1
    _ = a * (u * c) + (b * c) * v := h2
    _ = a * (u * c) + (a * k) * v := by rw [hbc]
    _ = a * (u * c + v * k) := h3

theorem isCoprimeE_mul_left {a b c : EInt} (hab : IsCoprimeE a c) (hbc : IsCoprimeE b c) :
    IsCoprimeE (a * b) c := by
  rcases hab with ⟨u1, v1, h1⟩
  rcases hbc with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2, u1 * a * v2 + v1 * v2 * c + v1 * u2 * b, ?_⟩
  have : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * v2 * c + v1 * u2 * b) * c =
      (u1 * a + v1 * c) * (u2 * b + v2 * c) := by
    apply ext <;> simp <;> grind
  rw [this, h1, h2, one_mul]

theorem isCoprimeE_mul_right {a b c : EInt} (hab : IsCoprimeE a b) (hac : IsCoprimeE a c) :
    IsCoprimeE a (b * c) :=
  isCoprimeE_symm (isCoprimeE_mul_left (isCoprimeE_symm hab) (isCoprimeE_symm hac))

theorem isCoprimeE_pow_right {a b : EInt} (h : IsCoprimeE a b) : ∀ k : Nat, IsCoprimeE a (b ^ k)
  | 0 => ⟨0, 1, by change 0 * a + 1 * 1 = 1; rw [zero_mul, one_mul, zero_add]⟩
  | k + 1 => by
    rw [pow_succ]
    exact isCoprimeE_mul_right (isCoprimeE_pow_right h k) h

theorem isCoprimeE_pow_left {a b : EInt} (h : IsCoprimeE a b) : ∀ k : Nat, IsCoprimeE (a ^ k) b
  | 0 => ⟨1, 0, by change 1 * 1 + 0 * b = 1; rw [one_mul, zero_mul, add_zero]⟩
  | k + 1 => by
    rw [pow_succ]
    exact isCoprimeE_mul_left (isCoprimeE_pow_left h k) h

theorem isCoprimeE_pow {a b : EInt} (h : IsCoprimeE a b) (m n : Nat) :
    IsCoprimeE (a ^ m) (b ^ n) :=
  isCoprimeE_pow_left (isCoprimeE_pow_right h n) m

/-! ### Prime Elements in Z[ζ₃] and UFD Coprime Power Extraction -/

def IrreducibleE (p : EInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ x y : EInt, p = x * y → IsUnitE x ∨ IsUnitE y

def PrimeE (p : EInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ a b : EInt, (p ∣ₑ (a * b)) → (p ∣ₑ a) ∨ (p ∣ₑ b)

theorem primeE_of_irreducibleE {p : EInt} (hirr : IrreducibleE p) : PrimeE p := by
  rcases hirr with ⟨hp0, hpnu, hfac⟩
  refine ⟨hp0, hpnu, ?_⟩
  intro a b hab
  by_cases hpa : p ∣ₑ a
  · exact .inl hpa
  · right
    have hcop : IsCoprimeE p a := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d ⟨k, hpk⟩ hda
      rcases hfac d k hpk with hdu | hku
      · exact hdu
      · exfalso
        rcases hku with ⟨kinv, hkinv⟩
        have hpd : p ∣ₑ d := ⟨kinv, by rw [hpk, mul_assoc, hkinv, mul_one]⟩
        exact hpa (dvdE_trans hpd hda)
    exact euclid_dvdE (isCoprimeE_symm (isCoprimeE_symm hcop)) hab

theorem primeE_dvd_pow {p a : EInt} (hp : PrimeE p) : ∀ k : Nat, (p ∣ₑ (a ^ k)) → (p ∣ₑ a)
  | 0 => fun h => by
    exfalso
    rcases h with ⟨c, hc⟩
    exact hp.2.1 ⟨c, hc.symm⟩
  | k + 1 => fun h => by
    rw [pow_succ] at h
    rcases hp.2.2 (a ^ k) a h with hk | ha
    · exact primeE_dvd_pow hp k hk
    · exact ha

theorem exists_primeE_dvd {c : EInt} (hc0 : c ≠ 0) (hcnu : ¬IsUnitE c) :
    ∃ p : EInt, PrimeE p ∧ (p ∣ₑ c) := by
  have wf : ∀ n : Nat, ∀ c : EInt, (norm c).toNat = n → c ≠ 0 → ¬IsUnitE c →
      ∃ p : EInt, PrimeE p ∧ (p ∣ₑ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcn hc0 hcnu
      by_cases hirr : IrreducibleE c
      · exact ⟨c, primeE_of_irreducibleE hirr, dvdE_refl c⟩
      · unfold IrreducibleE at hirr
        have hsplit : ∃ x y : EInt, c = x * y ∧ ¬IsUnitE x ∧ ¬IsUnitE y := by
          by_contra hall
          apply hirr
          refine ⟨hc0, hcnu, ?_⟩
          intro x y hxy
          by_contra hneither
          apply hall
          exact ⟨x, y, hxy, fun hx => hneither (.inl hx), fun hy => hneither (.inr hy)⟩
        rcases hsplit with ⟨x, y, rfl, hxnu, hynu⟩
        have hx0 : x ≠ 0 := fun h0 => hc0 (by rw [h0, zero_mul])
        have hy0 : y ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
        have hnx : 3 ≤ norm x := norm_ge_three_of_nonunit hx0 hxnu
        have hny : 3 ≤ norm y := norm_ge_three_of_nonunit hy0 hynu
        have hlt_int : norm x < norm (x * y) := by
          rw [norm_mul]
          have : norm x * 3 ≤ norm x * norm y :=
            Int.mul_le_mul_of_nonneg_left hny (by omega)
          omega
        have hlt_nat : (norm x).toNat < n := by omega
        obtain ⟨p, hp, hpx⟩ := ih (norm x).toNat hlt_nat x rfl hx0 hxnu
        exact ⟨p, hp, dvdE_mul_right y hpx⟩
  exact wf (norm c).toNat c rfl hc0 hcnu

private theorem one_pow_eint : ∀ k : Nat, (1 : EInt) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow_eint k, mul_one]

/-- UFD Coprime `k`-th Power Splitting Theorem in `Z[ζ₃]`. -/
theorem coprimeE_mul_eq_unit_mul_pow {a b u c : EInt} {k : Nat}
    (hk : 1 ≤ k) (hcop : IsCoprimeE a b) (hu : IsUnitE u) (heq : a * b = u * (c ^ k)) :
    ∃ u1 a1 u2 b1 : EInt,
      IsUnitE u1 ∧ IsUnitE u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0k : (0 : EInt) ^ k = 0 := by
      cases k with
      | zero => omega
      | succ m => rw [pow_succ, mul_zero]
    rw [h0k, mul_zero] at heq
    rcases mul_eq_zero heq with rfl | rfl
    · have hbu : IsUnitE b := by
        rcases hcop with ⟨x, y, hxy⟩
        rw [mul_zero, zero_add] at hxy
        exact ⟨y, by rw [mul_comm, hxy]⟩
      exact ⟨1, 0, b, 1, ⟨1, one_mul 1⟩, hbu,
             by rw [h0k, mul_zero], by rw [one_pow_eint, mul_one]⟩
    · have hau : IsUnitE a := by
        rcases hcop with ⟨x, y, hxy⟩
        rw [mul_zero, add_zero] at hxy
        exact ⟨x, by rw [mul_comm, hxy]⟩
      exact ⟨a, 1, 1, 0, hau, ⟨1, one_mul 1⟩,
             by rw [one_pow_eint, mul_one], by rw [h0k, mul_zero]⟩
  · have wf : ∀ n : Nat, ∀ a b u c : EInt, (norm c).toNat = n → c ≠ 0 →
        IsCoprimeE a b → IsUnitE u → a * b = u * (c ^ k) →
        ∃ u1 a1 u2 b1 : EInt,
          IsUnitE u1 ∧ IsUnitE u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro a b u c hcn hc0 hcop hu heq
        by_cases hc_unit : IsUnitE c
        · have hab_unit : IsUnitE (a * b) := by
            rw [heq]; exact isUnitE_mul hu (isUnitE_pow hc_unit k)
          have hau : IsUnitE a := isUnitE_of_mul_isUnitE_left hab_unit
          have hbu : IsUnitE b := isUnitE_of_mul_isUnitE_left (by rw [mul_comm]; exact hab_unit)
          exact ⟨a, 1, b, 1, hau, hbu,
                 by rw [one_pow_eint, mul_one], by rw [one_pow_eint, mul_one]⟩
        · obtain ⟨p, hp, c', rfl⟩ := exists_primeE_dvd hc0 hc_unit
          have hc'0 : c' ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
          have hnp : 3 ≤ norm p := norm_ge_three_of_nonunit hp.1 hp.2.1
          have hnc' : 1 ≤ norm c' := norm_pos hc'0
          have hlt_int : norm c' < norm (p * c') := by
            rw [norm_mul]
            have : 3 * norm c' ≤ norm p * norm c' :=
              Int.mul_le_mul_of_nonneg_right hnp (by omega)
            omega
          have hlt_nat : (norm c').toNat < n := by omega
          have hpk_dvd_ab : (p ^ k) ∣ₑ (a * b) := by
            refine ⟨u * (c' ^ k), ?_⟩
            rw [heq, mul_pow]
            apply ext <;> simp <;> grind
          have hp_dvd_ab : p ∣ₑ (a * b) := by
            have hp_dvd_pk : p ∣ₑ (p ^ k) := by
              cases k with
              | zero => omega
              | succ m => exact ⟨p ^ m, by rw [pow_succ, mul_comm]⟩
            exact dvdE_trans hp_dvd_pk hpk_dvd_ab
          have hpk0 : p ^ k ≠ 0 := by
            intro h0
            have hn0 : norm (p ^ k) = 0 := by rw [h0]; rfl
            rw [norm_pow] at hn0
            have hp_pos : 0 < (norm p) ^ k := int_pow_pos (by omega) k
            omega
          rcases hp.2.2 a b hp_dvd_ab with hpa | hpb
          · have hcop_pb : IsCoprimeE p b := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hdp hdb
              exact (isCoprimeE_iff_no_common_nonunit a b).mp hcop d (dvdE_trans hdp hpa) hdb
            have hcop_pkb : IsCoprimeE (p ^ k) b := isCoprimeE_pow_left hcop_pb k
            obtain ⟨a', rfl⟩ := euclid_dvdE hcop_pkb (by rw [mul_comm]; exact hpk_dvd_ab)
            have heq' : a' * b = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a' * b) = ((p ^ k) * a') * b := (mul_assoc _ _ _).symm
              rw [this, heq, mul_pow]
              apply ext <;> simp <;> grind
            have hcop' : IsCoprimeE a' b := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hda' hdb
              exact (isCoprimeE_iff_no_common_nonunit ((p ^ k) * a') b).mp hcop d
                (dvdE_mul_left (p ^ k) hda') hdb
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a' b u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, p * a1, u2, b1, hu1, hu2, ?_, rfl⟩
            rw [mul_pow]
            apply ext <;> simp <;> grind
          · have hcop_pa : IsCoprimeE p a := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hdp hda
              exact (isCoprimeE_iff_no_common_nonunit a b).mp hcop d hda (dvdE_trans hdp hpb)
            have hcop_pka : IsCoprimeE (p ^ k) a := isCoprimeE_pow_left hcop_pa k
            obtain ⟨b', rfl⟩ := euclid_dvdE hcop_pka hpk_dvd_ab
            have heq' : a * b' = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a * b') = a * ((p ^ k) * b') := by
                apply ext <;> simp <;> grind
              rw [this, heq, mul_pow]
              apply ext <;> simp <;> grind
            have hcop' : IsCoprimeE a b' := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hda hdb'
              exact (isCoprimeE_iff_no_common_nonunit a ((p ^ k) * b')).mp hcop d
                hda (dvdE_mul_left (p ^ k) hdb')
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a b' u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, a1, u2, p * b1, hu1, hu2, rfl, ?_⟩
            rw [mul_pow]
            apply ext <;> simp <;> grind
    exact wf (norm c).toNat a b u c rfl hc0 hcop hu heq

/-- Three-factor coprime `k`-th power splitting in `Z[ζ₃]`. -/
theorem coprimeE_mul3_eq_unit_mul_pow {a b c u d : EInt} {k : Nat}
    (hk : 1 ≤ k) (hab : IsCoprimeE a b) (hac : IsCoprimeE a c) (hbc : IsCoprimeE b c)
    (hu : IsUnitE u) (heq : a * b * c = u * (d ^ k)) :
    ∃ u1 a1 u2 b1 u3 c1 : EInt,
      IsUnitE u1 ∧ IsUnitE u2 ∧ IsUnitE u3 ∧
      a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) ∧ c = u3 * (c1 ^ k) := by
  have hab_c : IsCoprimeE (a * b) c := isCoprimeE_mul_left hac hbc
  obtain ⟨u12, ab1, u3, c1, hu12, hu3, hab_eq, hc_eq⟩ :=
    coprimeE_mul_eq_unit_mul_pow hk hab_c hu heq
  obtain ⟨u1, a1, u2, b1, hu1, hu2, ha_eq, hb_eq⟩ :=
    coprimeE_mul_eq_unit_mul_pow hk hab hu12 hab_eq
  exact ⟨u1, a1, u2, b1, u3, c1, hu1, hu2, hu3, ha_eq, hb_eq, hc_eq⟩

/-! ### Explicit Primality of ρ and 2 in Z[ζ₃] -/

theorem rho_dvd_iff (z : EInt) : (rho ∣ₑ z) ↔ (z.re + z.im) % 3 = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [rho]; omega
  · intro h
    refine ⟨⟨(2 * z.im - z.re) / 3, (z.im - 2 * z.re) / 3⟩, ?_⟩
    apply ext <;> simp [rho] <;> omega

theorem primeE_rho : PrimeE rho := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hu
    have := (isUnitE_iff_norm_eq_one rho).mp hu
    rw [norm_rho] at this; omega
  · intro a b hab
    rw [rho_dvd_iff] at hab ⊢
    rw [rho_dvd_iff]
    simp at hab
    have hident : (a.re * b.re - a.im * b.im) + (a.re * b.im + a.im * b.re - a.im * b.im) =
        (a.re + a.im) * (b.re + b.im) - 3 * (a.im * b.im) := by grind
    rw [hident] at hab
    have hmod : ((a.re + a.im) * (b.re + b.im)) % 3 = 0 := by omega
    by_cases ha : (a.re + a.im) % 3 = 0
    · exact .inl ha
    · right
      by_contra hb
      have ha1 : (a.re + a.im) % 3 = 1 ∨ (a.re + a.im) % 3 = 2 := by omega
      have hb1 : (b.re + b.im) % 3 = 1 ∨ (b.re + b.im) % 3 = 2 := by omega
      have hmul := Int.mul_emod (a.re + a.im) (b.re + b.im) 3
      rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;> rw [h1, h2] at hmul <;> omega

theorem two_dvd_iff (z : EInt) : (ofInt 2 ∣ₑ z) ↔ (z.re % 2 = 0 ∧ z.im % 2 = 0) := by
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨⟨z.re / 2, z.im / 2⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem primeE_two : PrimeE (ofInt 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hu
    have : norm (ofInt 2) = 1 := (isUnitE_iff_norm_eq_one (ofInt 2)).mp hu
    nomatch this
  · intro a b hab
    rw [two_dvd_iff] at hab ⊢
    rw [two_dvd_iff]
    simp at hab
    by_cases ha : a.re % 2 = 0 ∧ a.im % 2 = 0
    · exact .inl ha
    · right
      by_cases hb : b.re % 2 = 0 ∧ b.im % 2 = 0
      · exact hb
      · exfalso
        have ar : a.re % 2 = 0 ∨ a.re % 2 = 1 := by omega
        have ai : a.im % 2 = 0 ∨ a.im % 2 = 1 := by omega
        have br : b.re % 2 = 0 ∨ b.re % 2 = 1 := by omega
        have bi : b.im % 2 = 0 ∨ b.im % 2 = 1 := by omega
        rcases hab with ⟨hr_ab, hi_ab⟩
        have h1 : (a.re * b.re - a.im * b.im) % 2 =
            ((a.re % 2) * (b.re % 2) - (a.im % 2) * (b.im % 2)) % 2 := by
          rw [Int.sub_emod, Int.mul_emod a.re, Int.mul_emod a.im, ← Int.sub_emod]
        have h2 : (a.re * b.im + a.im * b.re - a.im * b.im) % 2 =
            ((a.re % 2) * (b.im % 2) + (a.im % 2) * (b.re % 2) - (a.im % 2) * (b.im % 2)) % 2 := by
          rw [Int.sub_emod, Int.add_emod, Int.mul_emod a.re, Int.mul_emod a.im,
              Int.mul_emod a.im b.im, ← Int.add_emod, ← Int.sub_emod]
        rcases ar with har | har <;> rcases ai with hai | hai <;>
          rcases br with hbr | hbr <;> rcases bi with hbi | hbi <;>
          simp_all

end EInt

/-! ### Elementary Coprime Power Splitting in Nat -/

namespace IntUFD

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_nat_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsNatPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsNatPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsNatPrime at hp
      have hcomp : ∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n := by
        by_contra hnone
        apply hp
        refine ⟨hn, ?_⟩
        intro d hdn
        have hd_pos : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          subst h0
          rcases hdn with ⟨k, hk⟩
          omega
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
        by_cases hd1 : d = 1
        · exact .inl hd1
        · by_cases hdn_eq : d = n
          · exact .inr hdn_eq
          · exfalso; exact hnone ⟨d, hdn, by omega, by omega⟩
      rcases hcomp with ⟨d, hdn, hd2, hdlt⟩
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

theorem nat_coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : Nat.Coprime a b) (hd : a ∣ b * c) :
    a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hd

theorem nat_prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact .inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hgp_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hgp_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      rcases hp.2 (Nat.gcd p a) hgp_dvd_p with h1 | hpeq
      · exact h1
      · exfalso; rw [← hpeq] at hpa; exact hpa hgp_dvd_a
    exact nat_coprime_dvd_of_dvd_mul hcop hd

/-- Coprime `k`-th power splitting in `Nat`: if `gcd(a, b) = 1` and `a * b = c ^ k` (`k ≥ 1`),
    then `a = a1 ^ k` and `b = b1 ^ k`. -/
theorem nat_coprime_mul_eq_pow {a b c k : Nat} (hk : 1 ≤ k)
    (hcop : Nat.Coprime a b) (heq : a * b = c ^ k) :
    ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
  have wf : ∀ m : Nat, ∀ a b : Nat, Nat.Coprime a b → a * b = m ^ k →
      ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hcop heq
      by_cases hm0 : m = 0
      · subst hm0
        have h0k : 0 ^ k = 0 := Nat.zero_pow (by omega)
        rw [h0k] at heq
        rcases Nat.mul_eq_zero.mp heq with rfl | rfl
        · have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
          subst hb1
          exact ⟨0, 1, h0k.symm, (Nat.one_pow k).symm⟩
        · have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
          subst ha1
          exact ⟨1, 0, (Nat.one_pow k).symm, h0k.symm⟩
      · by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.one_pow] at heq
          have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right heq
          have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left heq
          subst ha1; subst hb1
          exact ⟨1, 1, (Nat.one_pow k).symm, (Nat.one_pow k).symm⟩
        · have hm2 : 2 ≤ m := by omega
          obtain ⟨p, hp, c', rfl⟩ := exists_nat_prime_dvd hm2
          have hp2 : 2 ≤ p := hp.1
          have hc'pos : 0 < c' := by
            by_contra h0
            have hz : c' = 0 := by omega
            subst hz; omega
          have hc'_lt : c' < p * c' := by
            have : 1 * c' < p * c' := Nat.mul_lt_mul_of_pos_right (by omega) hc'pos
            omega
          have hpk_dvd : p ^ k ∣ a * b := ⟨c' ^ k, by rw [heq, Nat.mul_pow]⟩
          have hp_dvd : p ∣ a * b := by
            have : p ∣ p ^ k := ⟨p ^ (k - 1), by
              cases k with
              | zero => omega
              | succ r => simp [Nat.pow_succ, Nat.mul_comm]⟩
            exact Nat.dvd_trans this hpk_dvd
          have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
          rcases nat_prime_dvd_mul hp hp_dvd with hpa | hpb
          · have hcop_pb : Nat.Coprime p b := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p b ∣ p := Nat.gcd_dvd_left p b
              have hg_b : Nat.gcd p b ∣ b := Nat.gcd_dvd_right p b
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hga : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa (by rwa [← hpeq])
                rw [hcop] at hga
                have := Nat.le_of_dvd (by decide) hga
                omega
            have hcop_pkb : Nat.Coprime (p ^ k) b := Nat.Coprime.pow_left k hcop_pb
            obtain ⟨a', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pkb (by rw [Nat.mul_comm]; exact hpk_dvd)
            have heq' : a' * b = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a' * b) = (p ^ k * a') * b := (Nat.mul_assoc _ _ _).symm
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a' b :=
              Nat.Coprime.coprime_dvd_left (⟨p ^ k, Nat.mul_comm _ _⟩ : a' ∣ p ^ k * a') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a' b hcop' heq'
            exact ⟨p * a1, b1, (Nat.mul_pow p a1 k).symm, rfl⟩
          · have hcop_pa : Nat.Coprime p a := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
              have hg_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hgb : p ∣ Nat.gcd a b := Nat.dvd_gcd (by rwa [← hpeq]) hpb
                rw [hcop] at hgb
                have := Nat.le_of_dvd (by decide) hgb
                omega
            have hcop_pka : Nat.Coprime (p ^ k) a := Nat.Coprime.pow_left k hcop_pa
            obtain ⟨b', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pka hpk_dvd
            have heq' : a * b' = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a * b') = a * (p ^ k * b') := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (p ^ k) a, Nat.mul_assoc]
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a b' :=
              Nat.Coprime.coprime_dvd_right (⟨p ^ k, Nat.mul_comm _ _⟩ : b' ∣ p ^ k * b') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a b' hcop' heq'
            exact ⟨a1, p * b1, rfl, (Nat.mul_pow p b1 k).symm⟩
  exact wf c a b hcop heq

end IntUFD


open EInt

/-! ### Step 1: Cubes Modulo `ρ⁴ = 9` in `Z[ζ₃]` -/

theorem nine_dvd_iff (z : EInt) : (ofInt 9 ∣ₑ z) ↔ (z.re % 9 = 0 ∧ z.im % 9 = 0) := by
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨h1, h2⟩
    refine ⟨⟨z.re / 9, z.im / 9⟩, ?_⟩
    apply ext <;> simp <;> omega

/-- Every `ρ`-unit `γ ∈ Z[ζ₃]` (`ρ ∤ γ`) satisfies `γ³ ≡ ±1 (mod ρ⁴ = 9E)`. -/
theorem cube_mod_rho4 {γ : EInt} (hγ : ¬(rho ∣ₑ γ)) :
    (ofInt 9 ∣ₑ (γ ^ (3 : Nat) - 1)) ∨ (ofInt 9 ∣ₑ (γ ^ (3 : Nat) + 1)) := by
  rw [rho_dvd_iff] at hγ
  let r : EInt := ⟨γ.re % 9, γ.im % 9⟩
  let q : EInt := ⟨γ.re / 9, γ.im / 9⟩
  have hdecomp : γ = r + ofInt 9 * q := by
    apply ext
    · have := Int.mul_ediv_add_emod γ.re 9; simp [r, q]; omega
    · have := Int.mul_ediv_add_emod γ.im 9; simp [r, q]; omega
  have hcube_diff : ofInt 9 ∣ₑ (γ ^ (3 : Nat) - r ^ (3 : Nat)) := by
    refine ⟨ofInt 3 * r * r * q + ofInt 27 * r * q * q + ofInt 81 * q * q * q, ?_⟩
    rw [hdecomp, pow_three, pow_three]
    apply ext <;> simp <;> grind
  have hr_re : 0 ≤ r.re ∧ r.re < 9 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hr_im : 0 ≤ r.im ∧ r.im < 9 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hr_not3 : (r.re + r.im) % 3 ≠ 0 := by
    intro h3
    apply hγ
    have h1 := Int.mul_ediv_add_emod γ.re 9
    have h2 := Int.mul_ediv_add_emod γ.im 9
    have : γ.re + γ.im = (r.re + r.im) + 9 * (q.re + q.im) := by simp [r, q]; omega
    omega
  have ha_cases : r.re = 0 ∨ r.re = 1 ∨ r.re = 2 ∨ r.re = 3 ∨ r.re = 4 ∨
                  r.re = 5 ∨ r.re = 6 ∨ r.re = 7 ∨ r.re = 8 := by omega
  have hb_cases : r.im = 0 ∨ r.im = 1 ∨ r.im = 2 ∨ r.im = 3 ∨ r.im = 4 ∨
                  r.im = 5 ∨ r.im = 6 ∨ r.im = 7 ∨ r.im = 8 := by omega
  have hr_cube : (ofInt 9 ∣ₑ (r ^ (3 : Nat) - 1)) ∨ (ofInt 9 ∣ₑ (r ^ (3 : Nat) + 1)) := by
    rw [nine_dvd_iff, nine_dvd_iff]
    rcases r with ⟨ra, rb⟩
    simp at ha_cases hb_cases hr_not3 ⊢
    rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try contradiction) <;> decide
  rcases hr_cube with hminus | hplus
  · left
    have hsum := dvdE_add hcube_diff hminus
    have heq : (γ ^ (3 : Nat) - r ^ (3 : Nat)) + (r ^ (3 : Nat) - 1) = γ ^ (3 : Nat) - 1 := by
      apply ext <;> simp <;> omega
    rwa [heq] at hsum
  · right
    have hsum := dvdE_add hcube_diff hplus
    have heq : (γ ^ (3 : Nat) - r ^ (3 : Nat)) + (r ^ (3 : Nat) + 1) = γ ^ (3 : Nat) + 1 := by
      apply ext <;> simp <;> omega
    rwa [heq] at hsum

/-- Among the 6 units of `Z[ζ₃]`, only `+1` and `-1` are congruent to `±1 (mod ρ³)`. -/
theorem unit_mod_rho3_is_pm1 {u : EInt} (hu : IsUnitE u)
    (hmod : ((rho ^ (3 : Nat)) ∣ₑ (u - 1)) ∨ ((rho ^ (3 : Nat)) ∣ₑ (u + 1))) :
    u = 1 ∨ u = -1 := by
  have h1 : norm (rho ^ (3 : Nat)) = 27 := by decide
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega - 1) = 3 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega + 1) = 1 := by decide
      rw [h2] at hn; omega
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega - 1) = 1 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega + 1) = 3 := by decide
      rw [h2] at hn; omega
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega2 - 1) = 3 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega2 + 1) = 1 := by decide
      rw [h2] at hn; omega
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega2 - 1) = 1 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega2 + 1) = 3 := by decide
      rw [h2] at hn; omega

/-! ### Step 2: Exact `ρ`-Valuation Extraction and Gauss Cyclotomic Descent -/

theorem extract_rho_pow {z : EInt} (hz : z ≠ 0) :
    ∃ (k : Nat) (z0 : EInt), z = (rho ^ k) * z0 ∧ ¬(rho ∣ₑ z0) := by
  have wf : ∀ n : Nat, ∀ z : EInt, (norm z).toNat = n → z ≠ 0 →
      ∃ (k : Nat) (z0 : EInt), z = (rho ^ k) * z0 ∧ ¬(rho ∣ₑ z0) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn hz
      by_cases hdiv : rho ∣ₑ z
      · rcases hdiv with ⟨w, rfl⟩
        have hw0 : w ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
        have hnw_pos : 0 < norm w := norm_pos hw0
        have hlt_int : norm w < norm (rho * w) := by
          rw [norm_mul, norm_rho]; omega
        have hlt_nat : (norm w).toNat < n := by omega
        obtain ⟨k, z0, rfl, hndiv⟩ := ih (norm w).toNat hlt_nat w rfl hw0
        refine ⟨k + 1, z0, ?_, hndiv⟩
        rw [pow_succ]
        apply ext <;> simp <;> grind
      · exact ⟨0, z, (one_mul z).symm, hdiv⟩
  exact wf (norm z).toNat z rfl hz

theorem rho_adic_unique : ∀ (a b : Nat) {x y : EInt},
    ¬(rho ∣ₑ x) → ¬(rho ∣ₑ y) → (rho ^ a) * x = (rho ^ b) * y → a = b
  | 0, 0, _, _, _, _, _ => rfl
  | 0, b + 1, x, y, hx, _, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    have : rho ∣ₑ x := ⟨(rho ^ b) * y, by rw [heq]; apply ext <;> simp <;> grind⟩
    exact hx this
  | a + 1, 0, x, y, _, hy, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    have : rho ∣ₑ y := ⟨(rho ^ a) * x, by rw [← heq]; apply ext <;> simp <;> grind⟩
    exact hy this
  | a + 1, b + 1, x, y, hx, hy, heq => by
    have hrho0 : rho ≠ 0 := by decide
    have hcancel : (rho ^ a) * x = (rho ^ b) * y := by
      apply mul_left_cancel hrho0
      have h1 : rho * ((rho ^ a) * x) = ((rho ^ a) * rho) * x := by
        apply ext <;> simp <;> grind
      have h2 : rho * ((rho ^ b) * y) = ((rho ^ b) * rho) * y := by
        apply ext <;> simp <;> grind
      rw [h1, h2]
      exact heq
    exact congrArg Nat.succ (rho_adic_unique a b hx hy hcancel)

theorem not_rho_dvd_unit {u : EInt} (hu : IsUnitE u) : ¬(rho ∣ₑ u) := by
  intro hd
  rcases hu with ⟨v, huv⟩
  rcases hd with ⟨c, huc⟩
  exact primeE_rho.2.1 ⟨c * v, by rw [← mul_assoc, ← huc, huv]⟩

/-- Helper associativity lemma for 6-factor reordering (keeps `grind` clean). -/
private theorem mul_rearrange_prod (u0 r t u1 x u2 y : EInt) :
    (u0 * (r * t)) * (u1 * x) * (u2 * y) = r * ((u0 * u1 * u2) * t * x * y) := by
  apply ext <;> simp <;> grind

theorem isUnitE_neg {u : EInt} (hu : IsUnitE u) : IsUnitE (-u) := by
  rw [isUnitE_iff_norm_eq_one, norm_neg]
  exact (isUnitE_iff_norm_eq_one u).mp hu

/-- Core Gauss descent invariant (`★`): no pairwise coprime `ρ`-units `ξ, η, θ₀` satisfy
    `ξ³ + η³ + u · ρ^(3k) · θ₀³ = 0` for any `k ≥ 1` and unit `u ∈ E^×`. -/
theorem gauss_cubic_descent :
    ∀ (k : Nat), 1 ≤ k →
      ∀ (ξ η θ0 u : EInt),
        IsUnitE u →
        ¬(rho ∣ₑ ξ) → ¬(rho ∣ₑ η) → ¬(rho ∣ₑ θ0) →
        IsCoprimeE ξ η →
        ξ ^ (3 : Nat) + η ^ (3 : Nat) + u * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) ≠ 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 ξ η θ0 u hu hξ hη hθ0 hcop heq
    have h_negu : IsUnitE (-u) := isUnitE_neg hu
    -- Step 2.1: Show k ≥ 2 by reducing modulo ρ⁴ = 9!
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      have h9_ξ := cube_mod_rho4 hξ
      have h9_η := cube_mod_rho4 hη
      have hrho3_dvd : (rho ^ (3 : Nat)) ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat)) := by
        refine ⟨(-u) * (θ0 ^ (3 : Nat)), ?_⟩
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      have hrho_dvd_sum : rho ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat)) :=
        dvdE_trans ⟨rho ^ (2 : Nat), by decide⟩ hrho3_dvd
      have h9_to_rho : ∀ z : EInt, (ofInt 9 ∣ₑ z) → (rho ∣ₑ z) :=
        fun z hz => dvdE_trans ⟨rho ^ (3 : Nat), by decide⟩ hz
      have h9_sum : ofInt 9 ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat)) := by
        rcases h9_ξ with hx1 | hx2 <;> rcases h9_η with hy1 | hy2
        · exfalso
          have hsub := dvdE_sub hrho_dvd_sum (dvdE_add (h9_to_rho _ hx1) (h9_to_rho _ hy1))
          have h2eq : (ξ ^ (3 : Nat) + η ^ (3 : Nat)) - ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) - 1)) = ofInt 2 := by
            apply ext <;> simp <;> omega
          rw [h2eq, rho_dvd_iff] at hsub; revert hsub; decide
        · have hadd := dvdE_add hx1 hy2
          have heq0 : (ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) + 1) = ξ ^ (3 : Nat) + η ^ (3 : Nat) := by
            apply ext <;> simp <;> omega
          rwa [heq0] at hadd
        · have hadd := dvdE_add hx2 hy1
          have heq0 : (ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) - 1) = ξ ^ (3 : Nat) + η ^ (3 : Nat) := by
            apply ext <;> simp <;> omega
          rwa [heq0] at hadd
        · exfalso
          have hsub := dvdE_sub hrho_dvd_sum (dvdE_add (h9_to_rho _ hx2) (h9_to_rho _ hy2))
          have h2eq : (ξ ^ (3 : Nat) + η ^ (3 : Nat)) - ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) + 1)) = ofInt (-2) := by
            apply ext <;> simp <;> omega
          rw [h2eq, rho_dvd_iff] at hsub; revert hsub; decide
      rcases h9_sum with ⟨c, hc⟩
      have hrho4 : ofInt 9 = (rho ^ (3 : Nat)) * rho := by decide
      rw [hrho4] at hc
      have hsum_eq : ξ ^ (3 : Nat) + η ^ (3 : Nat) = (rho ^ (3 : Nat)) * ((-u) * (θ0 ^ (3 : Nat))) := by
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      rw [hsum_eq, mul_assoc] at hc
      have hdiv_theta : (-u) * (θ0 ^ (3 : Nat)) = rho * c :=
        mul_left_cancel (by decide : rho ^ (3 : Nat) ≠ 0) hc
      rcases primeE_rho.2.2 (-u) (θ0 ^ (3 : Nat)) ⟨c, hdiv_theta⟩ with hru | hrth
      · exact not_rho_dvd_unit h_negu hru
      · exact hθ0 (primeE_dvd_pow primeE_rho 3 hrth)
    -- Step 2.2: Rotate η by ω^j so ρ² ∣ (ξ + η')!
    have hexists_rot : ∃ η' : EInt,
        η' ^ (3 : Nat) = η ^ (3 : Nat) ∧ ¬(rho ∣ₑ η') ∧ IsCoprimeE ξ η' ∧
        ((rho ^ (2 : Nat)) ∣ₑ (ξ + η')) := by
      let B0 := ξ + η
      let B1 := omega * ξ + omega2 * η
      let B2 := omega2 * ξ + omega * η
      have hprod : B0 * B1 * B2 = (-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) := by
        have hfac : B0 * B1 * B2 = ξ ^ (3 : Nat) + η ^ (3 : Nat) := by
          dsimp [B0, B1, B2, omega, omega2]; apply ext <;> simp <;> grind
        rw [hfac]
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      have hθ0_nz : θ0 ≠ 0 := fun h0 => hθ0 ⟨0, by rw [h0, mul_zero]⟩
      have hprod_nz : B0 * B1 * B2 ≠ 0 := by
        rw [hprod]
        intro h0
        have hn0 : norm ((-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat))) = 0 := by rw [h0]; rfl
        rw [norm_mul, norm_mul, (isUnitE_iff_norm_eq_one (-u)).mp h_negu,
            Int.one_mul, norm_pow, norm_rho, norm_pow] at hn0
        have hp1 := int_pow_pos (by decide : (0 : Int) < 3) (3 * k)
        have hp2 := int_pow_pos (norm_pos hθ0_nz) 3
        have hp12 := Int.mul_pos hp1 hp2
        omega
      have hB_nz : B0 ≠ 0 ∧ B1 ≠ 0 ∧ B2 ≠ 0 :=
        ⟨fun h => hprod_nz (by rw [h, zero_mul, zero_mul]),
         fun h => hprod_nz (by rw [h, mul_zero, zero_mul]),
         fun h => hprod_nz (by rw [h, mul_zero])⟩
      obtain ⟨e0, c0, hB0_eq, hc0⟩ := extract_rho_pow hB_nz.1
      obtain ⟨e1, c1, hB1_eq, hc1⟩ := extract_rho_pow hB_nz.2.1
      obtain ⟨e2, c2, hB2_eq, hc2⟩ := extract_rho_pow hB_nz.2.2
      have hsum_e : e0 + e1 + e2 = 3 * k := by
        have lhs_eq : (rho ^ (e0 + e1 + e2)) * (c0 * c1 * c2) =
            (rho ^ (3 * k)) * ((-u) * (θ0 ^ (3 : Nat))) := by
          have : B0 * B1 * B2 = (rho ^ (e0 + e1 + e2)) * (c0 * c1 * c2) := by
            rw [hB0_eq, hB1_eq, hB2_eq, pow_add, pow_add]
            apply ext <;> simp <;> grind
          rw [← this, hprod]
          apply ext <;> simp <;> grind
        have hc012 : ¬(rho ∣ₑ (c0 * c1 * c2)) := by
          intro hd
          rcases primeE_rho.2.2 (c0 * c1) c2 hd with h01 | h2
          · rcases primeE_rho.2.2 c0 c1 h01 with h0 | h1
            · exact hc0 h0
            · exact hc1 h1
          · exact hc2 h2
        have hrhs_nd : ¬(rho ∣ₑ ((-u) * (θ0 ^ (3 : Nat)))) := by
          intro hd
          rcases primeE_rho.2.2 (-u) (θ0 ^ (3 : Nat)) hd with hru | hrth
          · exact not_rho_dvd_unit h_negu hru
          · exact hθ0 (primeE_dvd_pow primeE_rho 3 hrth)
        exact rho_adic_unique (e0 + e1 + e2) (3 * k) hc012 hrhs_nd lhs_eq
      have hge2 : 2 ≤ e0 ∨ 2 ≤ e1 ∨ 2 ≤ e2 := by omega
      rcases hge2 with he0 | he1 | he2
      · refine ⟨η, rfl, hη, hcop, ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, e0 = 2 + m := ⟨e0 - 2, by omega⟩
        have hB0_unfold : ξ + η = (rho ^ (2 + m)) * c0 := hB0_eq
        exact ⟨(rho ^ m) * c0, by rw [hB0_unfold, pow_add]; apply ext <;> simp <;> grind⟩
      · refine ⟨omega * η, ?_, ?_, ?_, ?_⟩
        · rw [mul_pow, omega_cube, one_mul]
        · intro hd; rcases primeE_rho.2.2 omega η hd with hw | hη'
          · exact not_rho_dvd_unit ⟨omega2, by decide⟩ hw
          · exact hη hη'
        · have hcop_w : IsCoprimeE ξ omega := ⟨0, omega2, by rw [zero_mul, zero_add]; decide⟩
          exact isCoprimeE_mul_right hcop_w hcop
        · obtain ⟨m, rfl⟩ : ∃ m, e1 = 2 + m := ⟨e1 - 2, by omega⟩
          refine ⟨omega2 * (rho ^ m) * c1, ?_⟩
          have hrel : ξ + omega * η = omega2 * B1 := by
            dsimp [B1, omega, omega2]; apply ext <;> simp <;> grind
          rw [hrel, hB1_eq, pow_add]
          apply ext <;> simp <;> grind
      · refine ⟨omega2 * η, ?_, ?_, ?_, ?_⟩
        · rw [mul_pow]
          have hw2_cube : omega2 ^ (3 : Nat) = 1 := by decide
          rw [hw2_cube, one_mul]
        · intro hd; rcases primeE_rho.2.2 omega2 η hd with hw | hη'
          · exact not_rho_dvd_unit ⟨omega, by decide⟩ hw
          · exact hη hη'
        · have hcop_w2 : IsCoprimeE ξ omega2 := ⟨0, omega, by rw [zero_mul, zero_add]; decide⟩
          exact isCoprimeE_mul_right hcop_w2 hcop
        · obtain ⟨m, rfl⟩ : ∃ m, e2 = 2 + m := ⟨e2 - 2, by omega⟩
          refine ⟨omega * (rho ^ m) * c2, ?_⟩
          have hrel : ξ + omega2 * η = omega * B2 := by
            dsimp [B2, omega, omega2]; apply ext <;> simp <;> grind
          rw [hrel, hB2_eq, pow_add]
          apply ext <;> simp <;> grind
    obtain ⟨η1_rot, hη_cube, hη_nd, hcop_rot, hB0_rho2⟩ := hexists_rot
    rw [← hη_cube] at heq
    let B0 := ξ + η1_rot
    let B1 := omega * ξ + omega2 * η1_rot
    let B2 := omega2 * ξ + omega * η1_rot
    rcases hB0_rho2 with ⟨q0, hB0_q0⟩
    have hξ_sub : ξ = (rho ^ (2 : Nat)) * q0 - η1_rot := by
      have : ξ + η1_rot = (rho ^ (2 : Nat)) * q0 := hB0_q0
      apply ext
      · have := congrArg EInt.re this; simp at this ⊢; omega
      · have := congrArg EInt.im this; simp at this ⊢; omega
    let Q0 := rho * q0
    let Q1 := rho * (1 - omega2 * rho) * q0 - η1_rot
    let Q2 := rho * (1 + omega * rho) * q0 + η1_rot
    have hB0_Q0 : B0 = rho * Q0 := by
      dsimp [B0, Q0]; rw [hB0_q0, pow_two]; apply ext <;> simp <;> grind
    have hB1_Q1 : B1 = rho * Q1 := by
      dsimp [B1, Q1, rho, omega, omega2]; rw [hξ_sub]; apply ext <;> simp [rho] <;> grind
    have hB2_Q2 : B2 = rho * Q2 := by
      dsimp [B2, Q2, rho, omega, omega2]; rw [hξ_sub]; apply ext <;> simp [rho] <;> grind
    have hQ1_nd : ¬(rho ∣ₑ Q1) := by
      intro hd
      apply hη_nd
      have h1 : rho ∣ₑ (rho * (1 - omega2 * rho) * q0) :=
        ⟨(1 - omega2 * rho) * q0, by apply ext <;> simp <;> grind⟩
      have hsub := dvdE_sub h1 hd
      have heq_η : rho * (1 - omega2 * rho) * q0 - Q1 = η1_rot := by
        dsimp [Q1]; apply ext <;> simp <;> omega
      rwa [heq_η] at hsub
    have hQ2_nd : ¬(rho ∣ₑ Q2) := by
      intro hd
      apply hη_nd
      have h1 : rho ∣ₑ (rho * (1 + omega * rho) * q0) :=
        ⟨(1 + omega * rho) * q0, by apply ext <;> simp <;> grind⟩
      have hsub := dvdE_sub hd h1
      have heq_η : Q2 - rho * (1 + omega * rho) * q0 = η1_rot := by
        dsimp [Q2]; apply ext <;> simp <;> omega
      rwa [heq_η] at hsub
    have hQ_sum : Q0 + Q1 + Q2 = 0 := by
      apply mul_left_cancel (by decide : rho ≠ 0)
      have h1 : rho * (Q0 + Q1 + Q2) = B0 + B1 + B2 := by
        rw [hB0_Q0, hB1_Q1, hB2_Q2]; apply ext <;> simp <;> grind
      have h2 : B0 + B1 + B2 = 0 := by
        dsimp [B0, B1, B2, omega, omega2]; apply ext <;> simp <;> grind
      rw [h1, h2, mul_zero]
    have hQ_prod : Q0 * Q1 * Q2 = (-u) * ((rho ^ (k - 1) * θ0) ^ (3 : Nat)) := by
      apply mul_left_cancel (by decide : rho ^ (3 : Nat) ≠ 0)
      have h1 : (rho ^ (3 : Nat)) * (Q0 * Q1 * Q2) = B0 * B1 * B2 := by
        rw [hB0_Q0, hB1_Q1, hB2_Q2, pow_three]; apply ext <;> simp <;> grind
      have h2 : B0 * B1 * B2 = (-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) := by
        have hfac : B0 * B1 * B2 = ξ ^ (3 : Nat) + η1_rot ^ (3 : Nat) := by
          dsimp [B0, B1, B2, omega, omega2]; apply ext <;> simp <;> grind
        rw [hfac]
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      have h3 : (rho ^ (3 : Nat)) * ((-u) * ((rho ^ (k - 1) * θ0) ^ (3 : Nat))) =
          (-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) := by
        rw [mul_pow, ← pow_mul]
        have hk_exp : 3 + (k - 1) * 3 = 3 * k := by omega
        have : (rho ^ (3 : Nat)) * ((-u) * ((rho ^ ((k - 1) * 3)) * (θ0 ^ (3 : Nat)))) =
            (-u) * ((rho ^ (3 : Nat)) * (rho ^ ((k - 1) * 3))) * (θ0 ^ (3 : Nat)) := by
          apply ext <;> simp <;> grind
        rw [this, ← pow_add, hk_exp]
      rw [h1, h2, h3]
    have hlin1 : omega * Q0 - Q1 = η1_rot := by
      apply mul_left_cancel (by decide : rho ≠ 0)
      have : rho * (omega * Q0 - Q1) = omega * B0 - B1 := by
        rw [hB0_Q0, hB1_Q1]; apply ext <;> simp <;> grind
      rw [this]; dsimp [B0, B1, rho, omega, omega2]; apply ext <;> simp <;> grind
    have hlin2 : omega2 * Q0 - Q1 = -ξ := by
      apply mul_left_cancel (by decide : rho ≠ 0)
      have : rho * (omega2 * Q0 - Q1) = omega2 * B0 - B1 := by
        rw [hB0_Q0, hB1_Q1]; apply ext <;> simp <;> grind
      rw [this]; dsimp [B0, B1, rho, omega, omega2]; apply ext <;> simp <;> grind
    have hcop01 : IsCoprimeE Q0 Q1 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd0 hd1
      have hd_η : d ∣ₑ η1_rot := by rw [← hlin1]; exact dvdE_sub (dvdE_mul_left omega hd0) hd1
      have hd_negξ : d ∣ₑ (-ξ) := by rw [← hlin2]; exact dvdE_sub (dvdE_mul_left omega2 hd0) hd1
      have hd_ξ : d ∣ₑ ξ := by rw [← neg_neg ξ]; exact dvdE_neg hd_negξ
      exact (isCoprimeE_iff_no_common_nonunit ξ η1_rot).mp hcop_rot d hd_ξ hd_η
    have hcop12 : IsCoprimeE Q1 Q2 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd1 hd2
      have hd0 : d ∣ₑ Q0 := by
        have hsum_neg : Q0 = -(Q1 + Q2) := by
          apply ext
          · have := congrArg EInt.re hQ_sum; simp at this ⊢; omega
          · have := congrArg EInt.im hQ_sum; simp at this ⊢; omega
        rw [hsum_neg]; exact dvdE_neg (dvdE_add hd1 hd2)
      exact (isCoprimeE_iff_no_common_nonunit Q0 Q1).mp hcop01 d hd0 hd1
    have hcop02 : IsCoprimeE Q0 Q2 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd0 hd2
      have hd1 : d ∣ₑ Q1 := by
        have hsum_neg : Q1 = -(Q0 + Q2) := by
          apply ext
          · have := congrArg EInt.re hQ_sum; simp at this ⊢; omega
          · have := congrArg EInt.im hQ_sum; simp at this ⊢; omega
        rw [hsum_neg]; exact dvdE_neg (dvdE_add hd0 hd2)
      exact (isCoprimeE_iff_no_common_nonunit Q0 Q1).mp hcop01 d hd0 hd1
    obtain ⟨u0, c0_root, u1, ξ1, u2, η1, hu0, hu1, hu2, hQ0_c, hQ1_c, hQ2_c⟩ :=
      coprimeE_mul3_eq_unit_mul_pow (by decide : 1 ≤ 3) hcop01 hcop02 hcop12 h_negu hQ_prod
    have hξ1_nd : ¬(rho ∣ₑ ξ1) := fun hd =>
      hQ1_nd (by rw [hQ1_c, pow_three]; exact dvdE_mul_left u1 (dvdE_mul_right _ (dvdE_mul_right _ hd)))
    have hη1_nd : ¬(rho ∣ₑ η1) := fun hd =>
      hQ2_nd (by rw [hQ2_c, pow_three]; exact dvdE_mul_left u2 (dvdE_mul_right _ (dvdE_mul_right _ hd)))
    have hθ0_nz : θ0 ≠ 0 := fun h0 => hθ0 ⟨0, by rw [h0, mul_zero]⟩
    have hc0_nz : c0_root ≠ 0 := by
      intro h0; subst h0
      have h03 : (0 : EInt) ^ (3 : Nat) = 0 := rfl
      have hQ0_z : Q0 = 0 := by rw [hQ0_c, h03, mul_zero]
      rw [hQ0_z, zero_mul, zero_mul] at hQ_prod
      have hn : norm ((-u) * ((rho ^ (k - 1) * θ0) ^ (3 : Nat))) = 0 := by rw [← hQ_prod]; rfl
      rw [norm_mul, (isUnitE_iff_norm_eq_one (-u)).mp h_negu, Int.one_mul,
          norm_pow, norm_mul, norm_pow, norm_rho] at hn
      have hp1 := int_pow_pos (by decide : (0 : Int) < 3) (k - 1)
      have hp2 := norm_pos hθ0_nz
      have hp3 := int_pow_pos (Int.mul_pos hp1 hp2) 3
      omega
    obtain ⟨m0, θ1, hc0_fac, hθ1_nd⟩ := extract_rho_pow hc0_nz
    have hm0_eq : 3 * m0 = 3 * (k - 1) := by
      have hprod_left : Q0 * Q1 * Q2 =
          (rho ^ (3 * m0)) * ((u0 * u1 * u2) * (θ1 ^ (3 : Nat)) * (ξ1 ^ (3 : Nat)) * (η1 ^ (3 : Nat))) := by
        rw [hQ0_c, hQ1_c, hQ2_c, hc0_fac, mul_pow, ← pow_mul, Nat.mul_comm m0 3]
        exact mul_rearrange_prod u0 (rho ^ (3 * m0)) (θ1 ^ 3) u1 (ξ1 ^ 3) u2 (η1 ^ 3)
      have hprod_right : Q0 * Q1 * Q2 =
          (rho ^ (3 * (k - 1))) * ((-u) * (θ0 ^ (3 : Nat))) := by
        rw [hQ_prod, mul_pow, ← pow_mul, Nat.mul_comm (k - 1) 3]
        rw [← mul_assoc (-u), mul_comm (-u), mul_assoc]
      rw [hprod_right] at hprod_left
      have hnd_l : ¬(rho ∣ₑ ((u0 * u1 * u2) * (θ1 ^ (3 : Nat)) * (ξ1 ^ (3 : Nat)) * (η1 ^ (3 : Nat)))) := by
        intro hd
        rcases primeE_rho.2.2 _ _ hd with h1 | h_eta1
        · rcases primeE_rho.2.2 _ _ h1 with h2 | h_xi1
          · rcases primeE_rho.2.2 _ _ h2 with h_units | h_th1
            · exact not_rho_dvd_unit (isUnitE_mul (isUnitE_mul hu0 hu1) hu2) h_units
            · exact hθ1_nd (primeE_dvd_pow primeE_rho 3 h_th1)
          · exact hξ1_nd (primeE_dvd_pow primeE_rho 3 h_xi1)
        · exact hη1_nd (primeE_dvd_pow primeE_rho 3 h_eta1)
      have hnd_r : ¬(rho ∣ₑ ((-u) * (θ0 ^ (3 : Nat)))) := by
        intro hd
        rcases primeE_rho.2.2 (-u) _ hd with hru | hrth
        · exact not_rho_dvd_unit h_negu hru
        · exact hθ0 (primeE_dvd_pow primeE_rho 3 hrth)
      exact rho_adic_unique (3 * m0) (3 * (k - 1)) hnd_l hnd_r hprod_left.symm
    have hm0 : m0 = k - 1 := by omega
    subst hm0
    rcases hu1 with ⟨u1_inv, hu1_inv⟩
    have hu1_inv_u : IsUnitE u1_inv := ⟨u1, by rw [mul_comm, hu1_inv]⟩
    let v_rel := u1_inv * u2
    let u_new := u1_inv * u0
    have hv_rel_u : IsUnitE v_rel := isUnitE_mul hu1_inv_u hu2
    have hu_new_u : IsUnitE u_new := isUnitE_mul hu1_inv_u hu0
    have hnew_sum : ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat)) +
        u_new * (rho ^ (3 * (k - 1))) * (θ1 ^ (3 : Nat)) = 0 := by
      have hmul : u1_inv * (Q1 + Q2 + Q0) = 0 := by
        have : Q1 + Q2 + Q0 = Q0 + Q1 + Q2 := by apply ext <;> simp <;> omega
        rw [this, hQ_sum, mul_zero]
      rw [hQ1_c, hQ2_c, hQ0_c, hc0_fac, mul_pow, ← pow_mul, Nat.mul_comm (k - 1) 3] at hmul
      have hrew : u1_inv * (u1 * (ξ1 ^ (3 : Nat)) + u2 * (η1 ^ (3 : Nat)) +
          u0 * ((rho ^ (3 * (k - 1))) * (θ1 ^ (3 : Nat)))) =
          (u1_inv * u1) * (ξ1 ^ (3 : Nat)) + v_rel * (η1 ^ (3 : Nat)) +
          u_new * (rho ^ (3 * (k - 1))) * (θ1 ^ (3 : Nat)) := by
        dsimp [v_rel, u_new]; apply ext <;> simp <;> grind
      have hinv1 : u1_inv * u1 = 1 := by rw [mul_comm, hu1_inv]
      rw [hrew, hinv1, one_mul] at hmul
      exact hmul
    have hrho3_rel : (rho ^ (3 : Nat)) ∣ₑ (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) := by
      obtain ⟨r_rem, hr_rem⟩ : ∃ r_rem, 3 * (k - 1) = 3 + r_rem := ⟨3 * (k - 1) - 3, by omega⟩
      refine ⟨(-u_new) * (rho ^ r_rem) * (θ1 ^ (3 : Nat)), ?_⟩
      rw [hr_rem, pow_add] at hnew_sum
      apply ext
      · have := congrArg EInt.re hnew_sum; simp at this ⊢; grind
      · have := congrArg EInt.im hnew_sum; simp at this ⊢; grind
    have h9_to_rho3 : ∀ z : EInt, (ofInt 9 ∣ₑ z) → ((rho ^ (3 : Nat)) ∣ₑ z) :=
      fun z hz => dvdE_trans ⟨rho, by decide⟩ hz
    have hξ1_mod := cube_mod_rho4 hξ1_nd
    have hη1_mod := cube_mod_rho4 hη1_nd
    have hv_pm1 : v_rel = 1 ∨ v_rel = -1 := by
      apply unit_mod_rho3_is_pm1 hv_rel_u
      rcases hξ1_mod with hx1 | hx2 <;> rcases hη1_mod with hy1 | hy2
      · right
        have h1 := dvdE_sub hrho3_rel (dvdE_add (h9_to_rho3 _ hx1) (dvdE_mul_left v_rel (h9_to_rho3 _ hy1)))
        have heq_v : (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) -
            ((ξ1 ^ (3 : Nat) - 1) + v_rel * (η1 ^ (3 : Nat) - 1)) = v_rel + 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v] at h1
      · left
        have h1 := dvdE_sub (dvdE_add (h9_to_rho3 _ hx1) (dvdE_mul_left v_rel (h9_to_rho3 _ hy2))) hrho3_rel
        have heq_v : ((ξ1 ^ (3 : Nat) - 1) + v_rel * (η1 ^ (3 : Nat) + 1)) -
            (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) = v_rel - 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v] at h1
      · left
        have h2 := dvdE_sub (dvdE_sub hrho3_rel (h9_to_rho3 _ hx2)) (dvdE_mul_left v_rel (h9_to_rho3 _ hy1))
        have heq_v2 : ((ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) - (ξ1 ^ (3 : Nat) + 1)) -
            v_rel * (η1 ^ (3 : Nat) - 1) = v_rel - 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v2] at h2
      · right
        have h2 := dvdE_sub (dvdE_add (h9_to_rho3 _ hx2) (dvdE_mul_left v_rel (h9_to_rho3 _ hy2))) hrho3_rel
        have heq_v2 : ((ξ1 ^ (3 : Nat) + 1) + v_rel * (η1 ^ (3 : Nat) + 1)) -
            (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) = v_rel + 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v2] at h2
    -- Also show IsCoprimeE ξ1 η1 from IsCoprimeE Q1 Q2:
    have hcop_ξη1 : IsCoprimeE ξ1 η1 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd1 hd2
      have hQ1_d : d ∣ₑ Q1 := by
        rw [hQ1_c, pow_three]; exact dvdE_mul_left u1 (dvdE_mul_right _ (dvdE_mul_right _ hd1))
      have hQ2_d : d ∣ₑ Q2 := by
        rw [hQ2_c, pow_three]; exact dvdE_mul_left u2 (dvdE_mul_right _ (dvdE_mul_right _ hd2))
      exact (isCoprimeE_iff_no_common_nonunit Q1 Q2).mp hcop12 d hQ1_d hQ2_d
    rcases hv_pm1 with hv1 | hvm1
    · rw [hv1, one_mul] at hnew_sum
      exact ih (k - 1) (by omega) (by omega) ξ1 η1 θ1 u_new hu_new_u hξ1_nd hη1_nd hθ1_nd hcop_ξη1 hnew_sum
    · -- v_rel = -1: absorb -1 into (-η1)³!
      have hneg_cube : (-1 : EInt) * (η1 ^ (3 : Nat)) = (-η1) ^ (3 : Nat) := by
        rw [pow_three, pow_three]; apply ext <;> simp <;> grind
      rw [hvm1, hneg_cube] at hnew_sum
      have hneg_η1_nd : ¬(rho ∣ₑ (-η1)) := fun hd =>
        hη1_nd (by rw [← neg_neg η1]; exact dvdE_neg hd)
      have hcop_neg : IsCoprimeE ξ1 (-η1) := by
        rcases hcop_ξη1 with ⟨a, b, hab⟩
        exact ⟨a, -b, by
          have : a * ξ1 + (-b) * (-η1) = a * ξ1 + b * η1 := by apply ext <;> simp <;> grind
          rw [this, hab]⟩
      exact ih (k - 1) (by omega) (by omega) ξ1 (-η1) θ1 u_new hu_new_u hξ1_nd hneg_η1_nd hθ1_nd hcop_neg hnew_sum

/-! ### Step 3: Proposition 2 — Full Fermat Cubic Exclusion over `Z[ζ₃]` -/

/-- No three `ρ`-units in `Z[ζ₃]` can have cubes summing to zero (modulo `ρ⁴ = 9E`). -/
theorem no_three_rho_unit_cubes {ξ η θ : EInt}
    (hξ : ¬(rho ∣ₑ ξ)) (hη : ¬(rho ∣ₑ η)) (hθ : ¬(rho ∣ₑ θ)) :
    ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat) ≠ 0 := by
  intro hsum
  have h1 := cube_mod_rho4 hξ
  have h2 := cube_mod_rho4 hη
  have h3 := cube_mod_rho4 hθ
  -- (±1) + (±1) + (±1) ∈ {±1, ±3}, none of which is divisible by 9!
  have h9_zero : ofInt 9 ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) := by
    rw [hsum]; exact dvdE_zero (ofInt 9)
  rcases h1 with hx1 | hx2 <;> rcases h2 with hy1 | hy2 <;> rcases h3 with hz1 | hz2
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy1) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) - 1)) = ofInt 3 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy1) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) + 1)) = ofInt 1 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy2) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) - 1)) = ofInt 1 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy2) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) + 1)) = ofInt (-1) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy1) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) - 1)) = ofInt 1 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy1) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) + 1)) = ofInt (-1) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy2) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) - 1)) = ofInt (-1) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy2) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) + 1)) = ofInt (-3) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide

/-- **Proposition 2 (Fermat's Last Theorem for Exponent 3 over `Z[ζ₃]`)**:
    `ξ³ + η³ + θ³ = 0` has NO nonzero solutions in `Z[ζ₃]`. -/
theorem prop2_no_nonzero_three_cubes :
    ∀ ξ η θ : EInt, ξ ≠ 0 → η ≠ 0 → θ ≠ 0 →
      ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat) ≠ 0 := by
  -- Strong induction on (norm ξ).toNat to cancel any common GCD factor:
  have wf : ∀ n : Nat, ∀ ξ η θ : EInt, (norm ξ).toNat = n →
      ξ ≠ 0 → η ≠ 0 → θ ≠ 0 →
      ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat) ≠ 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ξ η θ hξn hξ0 hη0 hθ0 hsum
      by_cases hcop_ξη : IsCoprimeE ξ η
      · -- Pairwise coprime! Show IsCoprimeE ξ θ and IsCoprimeE η θ as well:
        have hcop_ξθ : IsCoprimeE ξ θ := by
          rw [isCoprimeE_iff_no_common_nonunit]
          intro d hdξ hdθ
          by_cases hdu : IsUnitE d
          · exact hdu
          · exfalso
            have hd0 : d ≠ 0 := fun h0 => hξ0 (by rcases hdξ with ⟨c, hc⟩; rw [hc, h0, zero_mul])
            obtain ⟨p, hp, hpd⟩ := exists_primeE_dvd hd0 hdu
            have hpξ := dvdE_trans hpd hdξ
            have hpθ := dvdE_trans hpd hdθ
            have hp_η3 : p ∣ₑ (η ^ (3 : Nat)) := by
              have hη3_eq : η ^ (3 : Nat) = -((ξ ^ (3 : Nat)) + (θ ^ (3 : Nat))) := by
                apply ext
                · have := congrArg EInt.re hsum; simp at this ⊢; omega
                · have := congrArg EInt.im hsum; simp at this ⊢; omega
              rw [hη3_eq, pow_three, pow_three]
              exact dvdE_neg (dvdE_add (dvdE_mul_right _ (dvdE_mul_right _ hpξ))
                                       (dvdE_mul_right _ (dvdE_mul_right _ hpθ)))
            have hpη := primeE_dvd_pow hp 3 hp_η3
            exact hp.2.1 ((isCoprimeE_iff_no_common_nonunit ξ η).mp hcop_ξη p hpξ hpη)
        have hcop_ηθ : IsCoprimeE η θ := by
          rw [isCoprimeE_iff_no_common_nonunit]
          intro d hdη hdθ
          by_cases hdu : IsUnitE d
          · exact hdu
          · exfalso
            have hd0 : d ≠ 0 := fun h0 => hη0 (by rcases hdη with ⟨c, hc⟩; rw [hc, h0, zero_mul])
            obtain ⟨p, hp, hpd⟩ := exists_primeE_dvd hd0 hdu
            have hpη := dvdE_trans hpd hdη
            have hpθ := dvdE_trans hpd hdθ
            have hp_ξ3 : p ∣ₑ (ξ ^ (3 : Nat)) := by
              have hξ3_eq : ξ ^ (3 : Nat) = -((η ^ (3 : Nat)) + (θ ^ (3 : Nat))) := by
                apply ext
                · have := congrArg EInt.re hsum; simp at this ⊢; omega
                · have := congrArg EInt.im hsum; simp at this ⊢; omega
              rw [hξ3_eq, pow_three, pow_three]
              exact dvdE_neg (dvdE_add (dvdE_mul_right _ (dvdE_mul_right _ hpη))
                                       (dvdE_mul_right _ (dvdE_mul_right _ hpθ)))
            have hpξ := primeE_dvd_pow hp 3 hp_ξ3
            exact hp.2.1 ((isCoprimeE_iff_no_common_nonunit ξ η).mp hcop_ξη p hpξ hpη)
        -- Exactly one of ξ, η, θ is divisible by ρ:
        by_cases hrξ : rho ∣ₑ ξ
        · have hrη : ¬(rho ∣ₑ η) := fun h =>
            primeE_rho.2.1 ((isCoprimeE_iff_no_common_nonunit ξ η).mp hcop_ξη rho hrξ h)
          have hrθ : ¬(rho ∣ₑ θ) := fun h =>
            primeE_rho.2.1 ((isCoprimeE_iff_no_common_nonunit ξ θ).mp hcop_ξθ rho hrξ h)
          obtain ⟨k, ξ0, rfl, hξ0_nd⟩ := extract_rho_pow hξ0
          have hk1 : 1 ≤ k := by
            by_contra hk0; have h0 : k = 0 := by omega
            subst h0; rw [pow_zero, one_mul] at hrξ; exact hξ0_nd hrξ
          have hrew : η ^ (3 : Nat) + θ ^ (3 : Nat) +
              (1 : EInt) * (rho ^ (3 * k)) * (ξ0 ^ (3 : Nat)) = 0 := by
            rw [one_mul]
            rw [mul_pow, ← pow_mul, Nat.mul_comm k 3] at hsum
            apply ext
            · have := congrArg EInt.re hsum; simp at this ⊢; omega
            · have := congrArg EInt.im hsum; simp at this ⊢; omega
          exact gauss_cubic_descent k hk1 η θ ξ0 1 ⟨1, one_mul 1⟩ hrη hrθ hξ0_nd hcop_ηθ hrew
        · by_cases hrη : rho ∣ₑ η
          · have hrθ : ¬(rho ∣ₑ θ) := fun h =>
              primeE_rho.2.1 ((isCoprimeE_iff_no_common_nonunit η θ).mp hcop_ηθ rho hrη h)
            obtain ⟨k, η0, rfl, hη0_nd⟩ := extract_rho_pow hη0
            have hk1 : 1 ≤ k := by
              by_contra hk0; have h0 : k = 0 := by omega
              subst h0; rw [pow_zero, one_mul] at hrη; exact hη0_nd hrη
            have hrew : ξ ^ (3 : Nat) + θ ^ (3 : Nat) +
                (1 : EInt) * (rho ^ (3 * k)) * (η0 ^ (3 : Nat)) = 0 := by
              rw [one_mul]
              rw [mul_pow, ← pow_mul, Nat.mul_comm k 3] at hsum
              apply ext
              · have := congrArg EInt.re hsum; simp at this ⊢; omega
              · have := congrArg EInt.im hsum; simp at this ⊢; omega
            exact gauss_cubic_descent k hk1 ξ θ η0 1 ⟨1, one_mul 1⟩ hrξ hrθ hη0_nd hcop_ξθ hrew
          · by_cases hrθ : rho ∣ₑ θ
            · obtain ⟨k, θ0, rfl, hθ0_nd⟩ := extract_rho_pow hθ0
              have hk1 : 1 ≤ k := by
                by_contra hk0; have h0 : k = 0 := by omega
                subst h0; rw [pow_zero, one_mul] at hrθ; exact hθ0_nd hrθ
              have hrew : ξ ^ (3 : Nat) + η ^ (3 : Nat) +
                  (1 : EInt) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) = 0 := by
                rw [one_mul]
                rw [mul_pow, ← pow_mul, Nat.mul_comm k 3] at hsum
                exact hsum
              exact gauss_cubic_descent k hk1 ξ η θ0 1 ⟨1, one_mul 1⟩ hrξ hrη hθ0_nd hcop_ξη hrew
            · exact no_three_rho_unit_cubes hrξ hrη hrθ hsum
      · -- Not coprime: extract common prime divisor p of ξ and η, so p ∣ θ too, and descend!
        rw [isCoprimeE_iff_no_common_nonunit] at hcop_ξη
        have hex_d : ∃ d : EInt, (d ∣ₑ ξ) ∧ (d ∣ₑ η) ∧ ¬IsUnitE d := by
          by_contra hall
          apply hcop_ξη
          intro d hdξ hdη
          by_contra hdnu
          exact hall ⟨d, hdξ, hdη, hdnu⟩
        rcases hex_d with ⟨d, hdξ, hdη, hdnu⟩
        have hd0 : d ≠ 0 := fun h0 => hξ0 (by rcases hdξ with ⟨c, hc⟩; rw [hc, h0, zero_mul])
        obtain ⟨p, hp, hpd⟩ := exists_primeE_dvd hd0 hdnu
        obtain ⟨ξ', rfl⟩ := dvdE_trans hpd hdξ
        obtain ⟨η', rfl⟩ := dvdE_trans hpd hdη
        have hp_θ3 : p ∣ₑ (θ ^ (3 : Nat)) := by
          have hθ3_eq : θ ^ (3 : Nat) = -(((p * ξ') ^ (3 : Nat)) + ((p * η') ^ (3 : Nat))) := by
            apply ext
            · have := congrArg EInt.re hsum; simp at this ⊢; omega
            · have := congrArg EInt.im hsum; simp at this ⊢; omega
          rw [hθ3_eq, mul_pow, mul_pow, pow_three p]
          have hp_p3 : p ∣ₑ (p * p * p) := ⟨p * p, by apply ext <;> simp <;> grind⟩
          exact dvdE_neg (dvdE_add (dvdE_mul_right _ hp_p3) (dvdE_mul_right _ hp_p3))
        obtain ⟨θ', rfl⟩ := primeE_dvd_pow hp 3 hp_θ3
        have hp3_nz : p ^ (3 : Nat) ≠ 0 := by
          intro h0
          have hn : norm (p ^ (3 : Nat)) = 0 := by rw [h0]; rfl
          rw [norm_pow] at hn
          have := int_pow_pos (norm_pos hp.1) 3
          omega
        have hsum' : ξ' ^ (3 : Nat) + η' ^ (3 : Nat) + θ' ^ (3 : Nat) = 0 := by
          apply mul_left_cancel hp3_nz
          have : (p ^ (3 : Nat)) * (ξ' ^ (3 : Nat) + η' ^ (3 : Nat) + θ' ^ (3 : Nat)) =
              (p * ξ') ^ (3 : Nat) + (p * η') ^ (3 : Nat) + (p * θ') ^ (3 : Nat) := by
            rw [mul_pow, mul_pow, mul_pow]; apply ext <;> simp <;> grind
          rw [this, hsum, mul_zero]
        have hξ'0 : ξ' ≠ 0 := fun h0 => hξ0 (by rw [h0, mul_zero])
        have hη'0 : η' ≠ 0 := fun h0 => hη0 (by rw [h0, mul_zero])
        have hθ'0 : θ' ≠ 0 := fun h0 => hθ0 (by rw [h0, mul_zero])
        have hnp : 3 ≤ norm p := norm_ge_three_of_nonunit hp.1 hp.2.1
        have hnξ' : 1 ≤ norm ξ' := norm_pos hξ'0
        have hlt_int : norm ξ' < norm (p * ξ') := by
          rw [norm_mul]
          have : 3 * norm ξ' ≤ norm p * norm ξ' :=
            Int.mul_le_mul_of_nonneg_right hnp (by omega)
          omega
        exact ih (norm ξ').toNat (by omega) ξ' η' θ' rfl hξ'0 hη'0 hθ'0 hsum'
  exact fun ξ η θ hξ hη hθ => wf (norm ξ).toNat ξ η θ rfl hξ hη hθ



/-! ### Integer Cubic Fermat Theorem & Fermat Polynomial Definitions -/

theorem int_cubic_fermat_no_solution {X Y Z : Int}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    intPow X 3 + intPow Y 3 + intPow Z 3 ≠ 0 := by
  intro hsum
  have he : (EInt.ofInt X) ^ (3 : Nat) + (EInt.ofInt Y) ^ (3 : Nat) + (EInt.ofInt Z) ^ (3 : Nat) = 0 := by
    apply EInt.ext
    · simp
      simp only [intPow] at hsum
      grind
    · simp
  exact prop2_no_nonzero_three_cubes (EInt.ofInt X) (EInt.ofInt Y) (EInt.ofInt Z)
    (fun h => hX (EInt.ofInt_inj h))
    (fun h => hY (EInt.ofInt_inj h))
    (fun h => hZ (EInt.ofInt_inj h))
    he

def fermatKPoly (r : Int) (s n : Nat) : IntPoly :=
  polyAdd
    (polyScale (intPow (Int.ofNat s) n)
      (polyAdd (polyPow [0, 1] n) (polyPow [1, -1] n)))
    [intPow r n]

def scaledLPoly (r : Int) (s n : Nat) : IntPoly :=
  polyAdd
    (polyAdd (polyPow [0, 1] n) (polyPow [Int.ofNat s, -1] n))
    [intPow r n]

def evenCenteredPoly (r : Int) (s n : Nat) : IntPoly :=
  polyAdd
    (polyScale (intPow (Int.ofNat s) n)
      (polyAdd (polyPow [1, 1] n) (polyPow [1, -1] n)))
    [intPow (2 * r) n]

def halfCenteredPoly (r : Int) (s n : Nat) : IntPoly :=
  polyExtractEven (evenCenteredPoly r s n)

/-- General degree-2 ℚ-irreducibility criterion from absence of homogeneous rational roots. -/
theorem quadratic_irreducible_of_no_hom_root {c0 c1 c2 : Int} (hc2 : c2 ≠ 0)
    (hno : ∀ u v : Int, v ≠ 0 → c2 * (u * u) + c1 * (u * v) + c0 * (v * v) ≠ 0) :
    IsIrreducibleQPoly [c0, c1, c2] := by
  have hdegP : polyDeg [c0, c1, c2] = 2 := by
    apply (polyDeg_eq_of_lead (d := 2) _ _).1
    · exact hc2
    · intro k hk
      cases k with
      | zero => omega
      | succ j1 => cases j1 with | zero => omega | succ j2 => cases j2 with | zero => omega | succ _ => rfl
  refine ⟨by omega, ?_⟩
  intro m A B hm hdA hdB heq
  have hAne : polyTrim A ≠ [] := by intro h; simp [polyDeg, h] at hdA
  have hBne : polyTrim B ≠ [] := by intro h; simp [polyDeg, h] at hdB
  have hPne : polyTrim [c0, c1, c2] ≠ [] := polyTrim_ne_nil_of_coeff_ne_zero (k := 2) hc2
  have hd_sum : polyDeg A + polyDeg B = 2 := by
    have hm_d := (polyDeg_mul hAne hBne).2.1
    have hs_d := (polyDeg_scale_nonzero (c := Int.ofNat m) (int_ofNat_ne_zero hm) hPne).2.1
    rw [← polyDeg_eq_of_PolyEq heq, hs_d, hdegP] at hm_d
    exact hm_d.symm
  have hdA1 : polyDeg A = 1 := by omega
  have hdB1 : polyDeg B = 1 := by omega
  let a0 := polyCoeff A 0
  let a1 := polyCoeff A 1
  let b0 := polyCoeff B 0
  let b1 := polyCoeff B 1
  have ha1_ne : a1 ≠ 0 := by
    dsimp [a1]; have hl := polyCoeff_deg_eq_lead A hAne; rw [hdA1] at hl; rw [hl]
    exact polyLead_ne_zero hAne
  have heq0 := heq 0
  have heq1 := heq 1
  have heq2 := heq 2
  rw [polyCoeff_scale, polyCoeff_mul] at heq0 heq1 heq2
  simp only [finSumInt, Nat.sub_zero, Int.zero_add] at heq0 heq1 heq2
  have ha2_z : polyCoeff A 2 = 0 := polyCoeff_gt_deg A 2 (by omega)
  have hb2_z : polyCoeff B 2 = 0 := polyCoeff_gt_deg B 2 (by omega)
  change Int.ofNat m * c0 = a0 * b0 at heq0
  have h1_clean : Int.ofNat m * c1 = a0 * b1 + a1 * b0 := by
    dsimp [a0, a1, b0, b1]; exact heq1
  have h2_clean : Int.ofNat m * c2 = a1 * b1 := by
    have htmp : Int.ofNat m * c2 =
        polyCoeff A 0 * polyCoeff B 2 + polyCoeff A 1 * polyCoeff B 1 + polyCoeff A 2 * polyCoeff B 0 := heq2
    rw [ha2_z, hb2_z] at htmp
    dsimp [a1, b1]
    grind
  have hquad_m : Int.ofNat m * (c2 * ((-a0) * (-a0)) + c1 * ((-a0) * a1) + c0 * (a1 * a1)) = 0 := by
    have hcalc : Int.ofNat m * (c2 * ((-a0) * (-a0)) + c1 * ((-a0) * a1) + c0 * (a1 * a1)) =
        (Int.ofNat m * c2) * (a0 * a0) - (Int.ofNat m * c1) * (a0 * a1) + (Int.ofNat m * c0) * (a1 * a1) := by
      grind
    rw [hcalc, h2_clean, h1_clean, heq0]
    grind
  rcases Int.mul_eq_zero.mp hquad_m with hm0 | hroot
  · exact int_ofNat_ne_zero hm hm0
  · exact hno (-a0) a1 ha1_ne hroot

/-- **Theorem 2 (Unconditional)**: K_{a, 2} is irreducible over ℚ for all  = r / s ∈ ℚ. -/
theorem thm2_irreducible_deg_two (r : Int) {s : Nat} (hs : 1 ≤ s) :
    IsIrreducibleQPoly (fermatKPoly r s 2) := by
  let S := Int.ofNat s
  have hS_pos : 0 < S := by change 0 < (s : Int); omega
  have heq : PolyEq (fermatKPoly r s 2) [S * S + r * r, -(2 * (S * S)), 2 * (S * S)] := by
    intro k
    cases k with
    | zero => dsimp [fermatKPoly, S, polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
    | succ j1 =>
      cases j1 with
      | zero => dsimp [fermatKPoly, S, polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
      | succ j2 =>
        cases j2 with
        | zero => dsimp [fermatKPoly, S, polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
        | succ j3 => rfl
  rw [irreducible_polyEq_iff heq]
  apply quadratic_irreducible_of_no_hom_root
  · have : 0 < 2 * (S * S) := Int.mul_pos (by decide) (Int.mul_pos hS_pos hS_pos)
    omega
  · intro u v hv hzero
    have hid : 2 * (2 * (S * S) * (u * u) + -(2 * (S * S)) * (u * v) + (S * S + r * r) * (v * v)) =
        (S * (2 * u - v)) * (S * (2 * u - v)) + (S * v) * (S * v) + 2 * ((r * v) * (r * v)) := by
      grind
    have hz2 : 2 * (2 * (S * S) * (u * u) + -(2 * (S * S)) * (u * v) + (S * S + r * r) * (v * v)) = 0 := by
      rw [hzero, Int.mul_zero]
    rw [hid] at hz2
    have h1 := int_sq_nonneg (S * (2 * u - v))
    have h2 := int_sq_nonneg (r * v)
    have hSv_ne : S * v ≠ 0 := Int.mul_ne_zero (by omega) hv
    have h3 : 0 < (S * v) * (S * v) := by
      have hnn := int_sq_nonneg (S * v)
      have hnz : (S * v) * (S * v) ≠ 0 := Int.mul_ne_zero hSv_ne hSv_ne
      omega
    omega

/-- **Theorem 3 (Unconditional)**: K_{a, 3} is irreducible over ℚ for all  = r / s ∈ ℚ \\ {0, -1}. -/
theorem thm3_irreducible_deg_three {r : Int} {s : Nat} (hs : 1 ≤ s)
    (hr0 : r ≠ 0) (hr_neg1 : r + Int.ofNat s ≠ 0) :
    IsIrreducibleQPoly (fermatKPoly r s 3) := by
  let S := Int.ofNat s
  have hS_pos : 0 < S := by change 0 < (s : Int); omega
  have heq : PolyEq (fermatKPoly r s 3)
      [S * S * S + r * r * r, -(3 * (S * S * S)), 3 * (S * S * S)] := by
    intro k
    cases k with
    | zero => dsimp [fermatKPoly, S, polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
    | succ j1 =>
      cases j1 with
      | zero => dsimp [fermatKPoly, S, polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
      | succ j2 =>
        cases j2 with
        | zero => dsimp [fermatKPoly, S, polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
        | succ j3 =>
          cases j3 with
          | zero => dsimp [fermatKPoly, S, polyPow, polyMul, polyAdd, polyScale, intPow, polyCoeff]; grind
          | succ j4 => rfl
  rw [irreducible_polyEq_iff heq]
  apply quadratic_irreducible_of_no_hom_root
  · have : 0 < 3 * (S * S * S) :=
      Int.mul_pos (by decide) (Int.mul_pos (Int.mul_pos hS_pos hS_pos) hS_pos)
    omega
  · intro u v hv hzero
    have hcube : intPow (S * u) 3 + intPow (S * (v - u)) 3 + intPow (r * v) 3 = 0 := by
      have hv_mul : v * (3 * (S * S * S) * (u * u) + -(3 * (S * S * S)) * (u * v) +
          (S * S * S + r * r * r) * (v * v)) = 0 := by rw [hzero, Int.mul_zero]
      simp only [intPow]
      grind
    have hSr_sum_ne : S * S * S + r * r * r ≠ 0 := by
      intro hsum0
      have hfac : (r + S) * (4 * (S * S * S + r * r * r)) =
          (r + S) * (r + S) * ((2 * r - S) * (2 * r - S) + 3 * (S * S)) := by grind
      rw [hsum0, Int.mul_zero, Int.mul_zero] at hfac
      have hrs2_ne : (r + S) * (r + S) ≠ 0 := Int.mul_ne_zero hr_neg1 hr_neg1
      have hpos : 0 < (2 * r - S) * (2 * r - S) + 3 * (S * S) := by
        have h1 := int_sq_nonneg (2 * r - S)
        have h2 : 0 < S * S := Int.mul_pos hS_pos hS_pos
        omega
      rcases Int.mul_eq_zero.mp hfac.symm with h1 | h2
      · exact hrs2_ne h1
      · omega
    have hu0 : u ≠ 0 := by
      intro hz
      have hsim : (S * S * S + r * r * r) * (v * v) = 0 := by grind
      rcases Int.mul_eq_zero.mp hsim with h1 | h2
      · exact hSr_sum_ne h1
      · exact Int.mul_ne_zero hv hv h2
    have hvu0 : v - u ≠ 0 := by
      intro hz
      have huv : u = v := by omega
      subst huv
      have hsim : 3 * (S * S * S) * (u * u) + -(3 * (S * S * S)) * (u * u) +
          (S * S * S + r * r * r) * (u * u) = (S * S * S + r * r * r) * (u * u) := by grind
      rw [hsim] at hzero
      rcases Int.mul_eq_zero.mp hzero with h1 | h2
      · exact hSr_sum_ne h1
      · exact Int.mul_ne_zero hv hv h2
    exact int_cubic_fermat_no_solution
      (Int.mul_ne_zero (by omega) hu0)
      (Int.mul_ne_zero (by omega) hvu0)
      (Int.mul_ne_zero hr0 hv)
      hcube

end FermatPoly
