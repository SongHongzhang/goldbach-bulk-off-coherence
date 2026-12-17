import Mathlib

namespace BOC.HeightKnot

theorem segment (P M q : ℝ) (a : 0 < P) (b : 0 < M) (c : 0 < q) :
    (1+P/q)*(1+q/M)/P = 1/P+1/q+1/M+q/(P*M) := by
  field_simp
  ring

theorem spacing (q h e : ℝ) (a : 0 < q) (b : h ≤ q/2) (c : 0 ≤ e)
    (d : e ≤ 1/q^2) : 1/(2*q) ≤ 1/q - h*e := by
  have hs := (mul_le_mul_of_nonneg_right b c).trans
    (mul_le_mul_of_nonneg_left d (by positivity))
  have eq : q/2*(1/q^2) = 1/(2*q) := by field_simp
  rw [eq] at hs
  linarith [show 1/q = 2*(1/(2*q)) by field_simp]

theorem rowBound {ι : Type*} (s : Finset ι) (u w : ι → ℝ)
    (h : ℝ) (hw : ∀ i ∈ s, |w i| ≤ h) :
    (∑ i ∈ s, w i * |u i|)^2 ≤ (s.card:ℝ)*h^2 * ∑ i ∈ s, (u i)^2 := by
  have a : ∑ i ∈ s, w i ^ 2 ≤ (s.card:ℝ)*h^2 := by
    simpa using Finset.sum_le_sum (s := s) (fun i hi =>
      show w i ^ 2 ≤ h^2 by nlinarith [sq_abs (w i), abs_nonneg (w i), hw i hi])
  simpa only [sq_abs] using (Finset.sum_mul_sq_le_sq_mul_sq s w (fun i => |u i|)).trans
    (mul_le_mul_of_nonneg_right a (by positivity))

theorem blockLoss (P M K : ℝ) (a : 0 < P) :
    P*(K*M^2)=(P*M)^2*(K/P) := by field_simp

#print axioms segment
#print axioms spacing
#print axioms rowBound
#print axioms blockLoss

end BOC.HeightKnot
