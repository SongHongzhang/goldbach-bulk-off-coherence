import Mathlib

namespace BOC.HeightCircuit
open Finset
variable {R : Type*} [Ring R]

theorem pivot (a b c x y : R) :
    a*x+b*y-b*(y-c*x) = (a+b*c)*x := by noncomm_ring

theorem chain (a b c u v : R) :
    a*(b*u+c*v) = (a*b)*u+(a*c)*v := by noncomm_ring

theorem keep (a b c : R) : a+b*c-b*c = a := by simp

theorem horner (F T w z x : ℤ) :
    F*(T*x)+w*(z*x)=(F*T+w*z)*x := by ring

theorem last (M K x : ℤ) :
    M*x-((K*x+K*x)+x) = (M-(2*K+1))*x := by ring

theorem bit (b C x : ℤ) : C*x+C*x+b*x=(2*C+b)*x := by ring

theorem digit (q d z x : ℤ) : q*(z*x)+d*x=(q*z+d)*x := by ring

theorem sylvester (a b c d : ℤ) :
    (a+b)*(c+d)+(a-b)*(c-d) = 2*(a*c+b*d) := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bundle (H : ι → ι → ℤ) (q : ℤ)
    (h : ∀ i k, ∑ j, H j i * H j k = if i=k then q else 0)
    (x : ι → ℤ) (i : ι) :
    ∑ j, H j i * (∑ k, H j k*x k) = q*x i := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  simp

theorem normal (q z s d : ℤ) (h : z = q*s+d) : z-q*s=d := by omega

theorem volume (x r D : ℝ) (hr : 0 < r) (h : D ≤ r*x/2) :
    2*D/r ≤ x := by rw [div_le_iff₀ hr]; nlinarith

#print axioms pivot
#print axioms chain
#print axioms keep
#print axioms horner
#print axioms last
#print axioms bit
#print axioms digit
#print axioms sylvester
#print axioms bundle
#print axioms normal
#print axioms volume

end BOC.HeightCircuit
