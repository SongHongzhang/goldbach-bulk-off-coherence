import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightMatched

theorem scaling (a b c t : ℝ) :
    (a-c) + t^2*(a-2*b+c) =
    (1+t^2)*a-2*t^2*b+(t^2-1)*c := by ring

theorem increment (a b c t d : ℝ) :
    ((1+t^2)*a-2*t^2*(b+2*d)+(t^2-1)*c) -
    ((1+t^2)*a-2*t^2*b+(t^2-1)*c) = -4*t^2*d := by ring

theorem paired (x y u v : ℝ) :
    (x+y)*(u+v) - (x-y)*(u-v) = 2*(x*v+y*u) := by ring

theorem centered (a b t : ℝ) :
    -((1+t^2)*a-2*t^2*b+(t^2-1)*a) = 2*t^2*(b-a) := by ring

theorem crossing (k d : ℝ) (hd : 0 < d) :
    -(d-k) < k ∧ k < -(d-k-2*d) := by constructor <;> linarith

theorem greedy (size hit lost : ℕ) (h : size ≤ hit+lost)
    (hl : 2*lost ≤ size) : size ≤ 2*hit := by omega

theorem admissible (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1/2) (hy' : y ≤ 1/2)
    (hz : 0 ≤ z) (ha : 2*z ≤ x) (hb : 2*z ≤ y) :
    0 ≤ x*y+z ∧ 0 ≤ x-x*y-z ∧ 0 ≤ y-x*y-z ∧ 0 ≤ 1-x-y+x*y+z := by
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem mass (x y z : ℝ) :
    (x*y+z)+(x-x*y-z)+(y-x*y-z)+(1-x-y+x*y+z) = 1 := by ring

theorem dilution (m k d : ℝ) (hm : 0 < m) :
    k*(2*d*m)/m^2 = 2*k*d/m := by
  field_simp

theorem fraction (t : ℝ) (ht : t^2 ≤ 1) :
    0 ≤ 2*t^2/(1+t^2) ∧ 2*t^2/(1+t^2) ≤ 1 := by
  have h : 0 < 1+t^2 := by nlinarith [sq_nonneg t]
  exact ⟨div_nonneg (by nlinarith [sq_nonneg t]) h.le, (div_le_iff₀ h).mpr (by linarith)⟩

#print axioms scaling
#print axioms increment
#print axioms paired
#print axioms centered
#print axioms crossing
#print axioms greedy
#print axioms admissible
#print axioms mass
#print axioms dilution
#print axioms fraction

end BOC.HeightMatched
