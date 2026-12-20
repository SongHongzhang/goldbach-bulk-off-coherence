import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepCell

theorem both (x b : ℝ) :
    (x+b-1)^2 + (b+x-1)^2 = 2*(x+b-1)^2 := by ring

theorem flip (b : ℝ) :
    2*(0+b-1)^2 - 2*(1+b-1)^2 = 2*(1-2*b) := by ring

theorem restore (a b u : ℤ) :
    (a-u)+u=a ∧ (b+u)-u=b := by constructor <;> ring

theorem product (a b u v : ℤ) :
    ((a-u)+u)*((b+v)-v)=a*b := by ring

theorem capacity (a b c : ℝ) (hab : a ≤ b) (hbc : 2*b ≤ c) :
    a ≤ c-b := by linarith

theorem localize (q z w n t : ℤ) (hy : w=z+q*t) :
    (n-w)-(n-z) = -q*t := by rw [hy]; ring

theorem samePatch (h m n r c t d : ℝ) :
    h*((4*m+1)*(r+2*d)+c)/n-t-(h*((4*m+1)*r+c)/n-t)
      = h*(4*m+1)*2*d/n := by ring

theorem signs (b h k : ℝ) (hk : h < k) (hl : -h < b) (hu : b < h) :
    b+k > 0 ∧ b-k < 0 := by constructor <;> linarith

#print axioms both
#print axioms flip
#print axioms restore
#print axioms product
#print axioms capacity
#print axioms localize
#print axioms samePatch
#print axioms signs

end BOC.HeightStepCell
