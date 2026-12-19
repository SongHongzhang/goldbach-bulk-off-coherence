import Mathlib

namespace BOC.HeightTawnyPipit

theorem gain (b f u : ℝ) (hu : u ≤ 1) (hf : 1-b ≤ f) :
    max 0 (u-b-f) = max 0 (-b-f) := by
  rw [max_eq_left (by linarith : u-b-f ≤ 0),max_eq_left (by linarith : -b-f ≤ 0)]

theorem positiveLip (x y : ℝ) :
    |max 0 x - max 0 y| ≤ |x-y| := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_left hx,max_eq_left hy,sub_self,abs_zero]
    exact abs_nonneg _
  · rw [max_eq_left hx,max_eq_right hy,zero_sub,abs_neg,abs_of_nonneg hy,
        abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  · rw [max_eq_right hx,max_eq_left hy,sub_zero,abs_of_nonneg hx,
        abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · rw [max_eq_right hx,max_eq_right hy]

theorem averagePair {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2=∑ i ∈ s, ∑ j ∈ s, f i*f j := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem countOff (m c t : ℝ) (hm : 0 < m) :
    (m*c+m^2*t)/m^2=c/m+t := by field_simp

theorem budget (u v w k : ℝ) (h : u=v+w)
    (hv : |v| ≤ k) (hw : |w-1/2304| > k) :
    u ≤ 1/2304 ↔ w ≤ 1/2304 := by
  have hv' := abs_le.mp hv
  rcases lt_abs.mp hw with hw|hw <;> constructor <;> intro <;> linarith

theorem scaling (h c : ℝ) (hh : h ≠ 0) : h^2/2*(c/h^2)=c/2 := by field_simp

#print axioms gain
#print axioms positiveLip
#print axioms averagePair
#print axioms countOff
#print axioms budget
#print axioms scaling

end BOC.HeightTawnyPipit
