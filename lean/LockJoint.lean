import Mathlib

namespace BOC.LockJoint

theorem bounds (x y u v l r : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (h : 1 ≤ x ∨ 1 ≤ y ∨ (u = 1 ∧ v = 1 ∧ 1 ≤ l+r)) :
    1-u*v ≤ 1 ∧ 1 ≤ 1-u*v + x*u*v + y*v*u + l*v + r*u := by
  constructor
  · exact sub_le_self _ (mul_nonneg hu hv)
  rcases h with a | b | ⟨a,b,c⟩
  · have hh := mul_nonneg (sub_nonneg.mpr a) (mul_nonneg hu hv)
    linarith [show 0 ≤ y*v*u by positivity, mul_nonneg hl hv, mul_nonneg hr hu]
  · have hh := mul_nonneg (sub_nonneg.mpr b) (mul_nonneg hu hv)
    linarith [show 0 ≤ x*u*v by positivity, mul_nonneg hl hv, mul_nonneg hr hu]
  · rw [a,b]
    linarith

theorem force (W D z t B : ℝ) (hs : z ≤ B + D) (h : W*D ≤ z + t) :
    (W-1)*D ≤ B+t := by linarith

theorem indicator (a v : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    a*(1-v) ≤ a := by nlinarith

theorem compare (a b c d e : ℝ)
    (hu : a+b ≤ c+d+e) (ha : c-e ≤ a) (hb : d-e ≤ b) :
    |a-c| ≤ 2*e ∧ |b-d| ≤ 2*e := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem penalty (z t D W σ : ℝ) (hs : |σ| = 1) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : σ*(z-t)+W*D ≤ 0) : W*D ≤ z+t := by
  have hh : -(σ*(z-t)) ≤ z+t := by
    apply le_trans (neg_le_abs _)
    rw [abs_mul,hs,one_mul]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hz, abs_of_nonneg ht])
  linarith

theorem localValue (g c d b : ℝ) (k : ℕ) (hb : b ≠ 0) (hd : d = 2*((g*b^(2*k)) + g*(b-c)^(2*k)/2) -
    (g*b^(2*k) + g*(b-c)^(2*k)) - g*(b-c)^(2*k)) :
    d / b^(2*k) = g*(1-(1-c/b)^(2*k)) := by
  rw [hd, show 1-c/b = (b-c)/b by field_simp, div_pow]
  field_simp
  ring

end BOC.LockJoint
#print axioms BOC.LockJoint.bounds
#print axioms BOC.LockJoint.force
#print axioms BOC.LockJoint.indicator
#print axioms BOC.LockJoint.compare
#print axioms BOC.LockJoint.penalty
#print axioms BOC.LockJoint.localValue
