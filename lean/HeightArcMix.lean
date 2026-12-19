import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightArcMix

theorem shifted (x : ℝ) :
    2*(1-x)-(1-(2*x^2-1)) = -2*(1-x)*x := by ring

theorem centered (x n q Y : ℝ) :
    (x-n/2)*((1+Y)/3) - (x-n/2)*((1+q)/3) =
    (x-n/2)*(Y-q)/3 := by ring

theorem mixed (a b x y u v r s w t z : ℝ) :
    let Q := fun i j k l : ℝ => (a - z*(i+j)/2)*(b - z*(k+l)/2)
    Q x u r w + Q y v s t - Q x v r t - Q y u s w =
      z^2 / 4 * ((x-y)*(w-t)+(u-v)*(r-s)) := by
  dsimp
  ring

theorem budget {I : Type} (s : Finset I) (f g : I → ℝ) (m : ℝ)
    (h : ∑ i ∈ s, f i = m) (k : ∑ i ∈ s, g i = m) :
    ∑ i ∈ s, ((f i + g i) * (1/2)) = m := by
  rw [← Finset.sum_mul, Finset.sum_add_distrib, h, k]
  ring

theorem vertex (a b c d m r : ℝ) (h : 4*r ≤ a+b-c-d) :
    m+r ≤ a ∨ m+r ≤ b ∨ c ≤ m-r ∨ d ≤ m-r := by
  by_contra! hn
  rcases hn with ⟨ha, hb, hc, hd⟩
  linarith

theorem mass (B K e : ℝ) :
    B*(B*K+e)^2 = B^3*K^2 + B*e*(2*B*K+e) := by ring

theorem exactScale (B H : ℝ) (h : B^3 * H^2 = 1) :
    H^2 * B^4 = B := by
  calc
    _ = B * (B^3 * H^2) := by ring
    _ = _ := by rw [h, mul_one]

#print axioms shifted
#print axioms centered
#print axioms mixed
#print axioms budget
#print axioms vertex
#print axioms mass
#print axioms exactScale

end BOC.HeightArcMix
