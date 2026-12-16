import Mathlib

namespace BOC.HeightTern

theorem nextLine {K : Type} [Field K] (a b c d s t : K)
    (hd : a*d-b*c ≠ 0) (hs : b+s*d=0) (ht : b+t*d=0) : s = t := by
  have hn : d ≠ 0 := by
    intro he
    rw [he, mul_zero, add_zero] at hs
    exact hd (by rw [he, hs]; ring)
  apply mul_right_cancel₀ hn
  exact add_left_cancel (hs.trans ht.symm)

theorem primitiveMass (p : ℝ) (hp : 1 < p) :
    p/(p+1) + (p-1)/(p*(p+1)) + (p-1)/(p^2*(p+1)) + 1/(p^2*(p+1)) = 1 := by
  have : 0 < p := by linarith
  field_simp
  ring

theorem imprimitiveMass (p : ℝ) (hp : 1 < p) :
    p/(p+1) + 1/(p+1) = 1 := by
  field_simp

theorem lastTwo (p : ℝ) (hp : 1 < p) :
    (p^2*(p+1)) * ((p-1)/(p^2*(p+1))/(p+1) + 1/(p^2*(p+1)) +
      (1/p^2)*(1/(p+1))/(p+1)) = 1+p/(p+1) := by
  have : 0 < p := by linarith
  field_simp
  ring

theorem addOne (p : ℝ) (hp : 1 < p) :
    (p^2*(p+1)) * ((p-1)/(p*(p+1))/(p*(p+1)) +
      (1/p^2)*(p/(p+1))/(p*(p+1))) = p/(p+1) := by
  have : 0 < p := by linarith
  field_simp
  ring

theorem addZero (p : ℝ) (hp : 1 < p) :
    (p^2*(p+1)) * (p/(p+1))/(p^2*(p+1)) = p/(p+1) := by
  have : 0 < p := by linarith
  field_simp

theorem localLoss (p i : ℝ) (hp : 1 < p) (hi : 0 ≤ i) :
    0 ≤ Real.log (1+i) - Real.log (1+i*p/(p+1)) ∧
    Real.log (1+i) - Real.log (1+i*p/(p+1)) ≤ 1/p := by
  have hp' : 0 < p := by linarith
  have he : i*p/(p+1) ≤ i := by
    rw [div_le_iff₀ (by linarith : 0 < p+1)]
    nlinarith
  have h : 0 < 1+i*p/(p+1) := by positivity
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log h (by linarith))
  · rw [← Real.log_div (by positivity) h.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ h]
    field_simp
    nlinarith

theorem average {ι : Type} (s : Finset ι) (f : ι → ℝ) (hs : s.Nonempty) :
    ∃ i ∈ s, (∑ j ∈ s, f j) ≤ s.card * f i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_max_image s f hs
  refine ⟨i, hi, ?_⟩
  simpa using (Finset.sum_le_sum (s := s) (g := fun _ => f i) h)

#print axioms nextLine
#print axioms primitiveMass
#print axioms imprimitiveMass
#print axioms lastTwo
#print axioms addOne
#print axioms addZero
#print axioms localLoss
#print axioms average

end BOC.HeightTern
