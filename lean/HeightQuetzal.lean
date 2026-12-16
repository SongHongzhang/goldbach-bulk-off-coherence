import Mathlib

namespace BOC.HeightQuetzal

theorem conflict (j : ℕ) (h : j%3 ≠ 0) :
    (1+j)%3=0 ∨ (2+j)%3=0 := by omega

theorem noWrap (a b c d m : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (hm : 4 < m) :
    (a+b+c+d)%m=0 ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  rw [Nat.mod_eq_of_lt (show a+b+c+d < m by omega)]
  omega

theorem mixed {ι : Type*} (s : Finset ι) (x y : ι → ℂ) (a b : ℂ)
    (h : ∑ i ∈ s, x i * y i = s.card * (a*b))
    (hx : ∑ i ∈ s, x i = s.card * a) (hy : ∑ i ∈ s, y i = s.card * b) :
    ∑ i ∈ s, (x i - a) * (y i - b) = 0 := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h, hx, hy]
  ring

theorem realSlice (z : ℂ) (b u v : ℝ) :
    ((b:ℂ) + u*z^2 - v*z).re = b + u*(z.re^2-z.im^2) - v*z.re := by
  simp [sq, Complex.mul_re]

theorem sliceBound (b x y u v : ℝ) (h : x^2 + y^2 = 1)
    (hx : 0 ≤ x) (hh : x ≤ 1/2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    b+u*(x^2-y^2)-v*x ≤ b-u/2 := by
  have he : x^2-y^2 ≤ -(1/2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left he hu, mul_nonneg hv hx]

theorem deficit (b u : ℝ) (h : b ≤ 1/100) (hu : 1/4 ≤ u) :
    b-u/2 ≤ -(1/10) := by linarith

theorem pairEnergy (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

theorem sparse (m s e : ℝ) (h : m^2 ≤ s*e)
    (he : 0 < e) : m^2/e ≤ s := (div_le_iff₀ he).mpr h

#print axioms conflict
#print axioms noWrap
#print axioms mixed
#print axioms realSlice
#print axioms sliceBound
#print axioms deficit
#print axioms pairEnergy
#print axioms sparse
end BOC.HeightQuetzal
