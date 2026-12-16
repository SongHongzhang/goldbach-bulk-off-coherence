import Mathlib

namespace BOC.HeightTide

theorem curvature (v : ℝ) :
    (1+2*v)^2 ≤ 4*((2+v+v^2)-1) := by nlinarith

theorem pair (z : ℂ) (ha : 2-z ≠ 0) (hb : 2+z ≠ 0) :
    (2/(2-z)+2/(2+z))/2 = 4/(4-z^2) := by
  have h : 4-z^2 ≠ 0 := by rw [show 4-z^2=(2-z)*(2+z) by ring]; exact mul_ne_zero ha hb
  field_simp
  ring

theorem second (z : ℂ) (ha : 4-z ≠ 0) (hb : 4+z ≠ 0) :
    (4/(4-z)+4/(4+z))/2 = 16/(16-z^2) := by
  have h : 16-z^2 ≠ 0 := by rw [show 16-z^2=(4-z)*(4+z) by ring]; exact mul_ne_zero ha hb
  field_simp
  ring

theorem rotate (z : ℂ) : (Complex.I*z)^2 = -(z^2) := by
  rw [mul_pow,Complex.I_sq,neg_one_mul]

theorem geometric (z : ℂ) (k : ℕ) (h : 4-z ≠ 0) :
    4/(4-z) = (∑ j ∈ Finset.range k, (z/4)^j) + (z/4)^k * (4/(4-z)) := by
  have e := geom_sum_mul (z/4) k
  field_simp
  linear_combination 4*e

theorem opposite (z : ℂ) (ha : 16-z ≠ 0) (hb : 16+z ≠ 0) :
    (16/(16-z)-16/(16+z))/2 = 16*z/(256-z^2) := by
  have h : 256-z^2 ≠ 0 := by rw [show 256-z^2=(16-z)*(16+z) by ring]; exact mul_ne_zero ha hb
  field_simp
  ring

theorem separate (u v w d e : ℝ) (he : |e| ≤ d/2)
    (hu : u=w+d+e) (hv : v=w-d+e) : w+d/2 ≤ u ∧ v ≤ w-d/2 := by
  rw [abs_le] at he
  constructor <;> linarith

theorem choose (x y b : ℝ) (h : b ≤ (x+y)/2) : b ≤ x ∨ b ≤ y := by
  by_contra! a
  linarith

theorem evenFilter (z : ℂ) (k : ℕ) :
    (z^(2*k)+(-z)^(2*k))/2=(z^2)^k := by
  rw [pow_mul,pow_mul,neg_sq]
  ring

theorem oddFilter (z : ℂ) (k : ℕ) :
    (z^(2*k+1)+(-z)^(2*k+1))/2=0 := by
  rw [pow_succ,pow_succ,pow_mul,pow_mul,neg_sq]
  ring

#print axioms curvature
#print axioms pair
#print axioms second
#print axioms rotate
#print axioms geometric
#print axioms opposite
#print axioms separate
#print axioms choose
#print axioms evenFilter
#print axioms oddFilter

end BOC.HeightTide
