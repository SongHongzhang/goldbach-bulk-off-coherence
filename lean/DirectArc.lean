import Mathlib

namespace BOC.DirectArc

open Finset

theorem variational {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (h : ∀ x y, B x y = B y x)
    (y z : V) :
    B y y = 2 * B y z - B z z + B (y-z) (y-z) := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [h z y]
  ring

theorem remove {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    2 * (∑ i ∈ s, a i * (a i - b i)) - (∑ i ∈ s, (a i - b i)^2) =
      ∑ i ∈ s, (a i ^ 2 - b i ^ 2) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem linear {p c : ℝ} :
    ((1-p*c)/(p-1))^2 =
      (1-2*p*c+p^2*c^2)/(p-1)^2 := by
  rw [div_pow]
  congr 1
  ring

theorem cross (a b c d z : ℝ) :
    2*(z*a)*b + 2*(z*c)*d ≤
      2*z^2*(a^2+c^2) + (b^2+d^2)/2 := by
  nlinarith [sq_nonneg (2*z*a-b), sq_nonneg (2*z*c-d)]

theorem reflect {H t : ℝ} (x : ℝ)
    (hx : x = H ∨ x = -H) :
    t^2*x/(x^2+t^2) = t^2/(H^2+t^2)*x := by
  rcases hx with h | h <;> rw [h] <;> ring

end BOC.DirectArc
#print axioms BOC.DirectArc.variational
#print axioms BOC.DirectArc.remove
#print axioms BOC.DirectArc.linear
#print axioms BOC.DirectArc.cross
#print axioms BOC.DirectArc.reflect
