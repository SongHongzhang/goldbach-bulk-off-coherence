import Mathlib

namespace BOC.Reciprocal

theorem balance {m : ℝ} (hm : 0 < m) (A B : ℝ) :
    (m/(m+1)*A + (m-2+(m+1)/m)*B)/m =
      (A + m*(1+1/m^3)*B)/(m+1) := by
  field_simp
  ring

theorem cost {m A B : ℝ} (hm : 0 < m) (hA : 0 ≤ A) :
    (m/(m+1)*A + (m-2+(m+1)/m)*B)/m ≤
      (1+1/m^3)*((A+m*B)/(m+1)) := by
  rw [balance hm]
  field_simp
  linarith

theorem exceptional {p : ℝ} (hp : 2 < p) :
    (p-1)/(p-2) = p/(p-1)*(1+1/(p*(p-2))) := by
  have ha : 0 < p - 1 := by linarith
  have hb : 0 < p - 2 := by linarith
  have hc : 0 < p := by linarith
  field_simp
  ring

theorem paired {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    2*a*b ≤ u*a^2 + u⁻¹*b^2 := by
  field_simp
  nlinarith [sq_nonneg (u*a-b)]

theorem majorant {b t ε r : ℝ} (h : |t-b| ≤ ε) (hr : 0 ≤ r) :
    b*r ≤ (t+ε)*r ∧ (t+ε)*r ≤ (b+2*ε)*r := by
  rw [abs_le] at h
  constructor <;> exact mul_le_mul_of_nonneg_right (by linarith) hr

end BOC.Reciprocal
#print axioms BOC.Reciprocal.balance
#print axioms BOC.Reciprocal.cost
#print axioms BOC.Reciprocal.exceptional
#print axioms BOC.Reciprocal.paired
#print axioms BOC.Reciprocal.majorant
