import Mathlib

namespace BOC.CompactShift

theorem tilt {p w : ℝ} (hp : 2 < p) (hw : 1 ≤ w) {z : ℝ}
    (hz : z^2 = p-2) (a b : ℝ) :
    a^2 + b^2 + (w-1)/(p-1)*(a-z*b)^2 ≤
      (1+2*w/(p-1))*a^2 + 3*w*b^2 := by
  have ht : 0 < p-1 := by linarith
  have h1 : (a-z*b)^2 ≤ 2*a^2+2*(p-1)*b^2 := by
    have h2 := sq_nonneg (a+z*b)
    nlinarith [congrArg (fun x : ℝ => x*b^2) hz, sq_nonneg b]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (w-1)/(p-1) by
    exact div_nonneg (by linarith) ht.le)
  apply le_trans (add_le_add le_rfl h3)
  field_simp
  nlinarith [mul_nonneg ht.le (show 0 ≤ (w+1)*b^2 by
    exact mul_nonneg (by linarith) (sq_nonneg b)), sq_nonneg a]

theorem project {a b : ℕ} (ha : a^4 < b) :
    (a*b)^3 < b^4 := by
  have h : a^3 ≤ a^4 := by
    by_cases he : a = 0
    · simp [he]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [mul_pow, show b^4 = b*b^3 by ring]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h ha) (pow_pos (by omega) _)

theorem block {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v ≤ 1) : 2*u*v ≤ u^2+v^2 ∧ u*v ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg (u-v)]

theorem tail {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {t : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, t ≤ f i) :
    t * ∑ i ∈ s, w i ≤ ∑ i ∈ s, f i * w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ht i hi) (hw i hi)

end BOC.CompactShift
#print axioms BOC.CompactShift.tilt
#print axioms BOC.CompactShift.project
#print axioms BOC.CompactShift.block
#print axioms BOC.CompactShift.tail
