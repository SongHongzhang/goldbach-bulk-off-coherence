import Mathlib

open Finset

namespace BOC.RationalTwist

/-- On a complete period only multiples of the denominator survive. -/
theorem period {k p d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z k)
    (hp : k.Coprime p) :
    ∑ j ∈ range k, z ^ (p*d*j) = if k ∣ d then (k:ℂ) else 0 := by
  have he : z ^ (p*d) = 1 ↔ k ∣ d := (hz.pow_eq_one_iff_dvd _).trans hp.dvd_mul_left
  simp_rw [pow_mul z (p*d)]
  split_ifs with hd
  · simp [he.mpr hd]
  have h1 := mt he.mp hd
  have hk : (z ^ (p*d)) ^ k = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have h := geom_sum_mul (z ^ (p*d)) k
  rw [hk, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)

theorem projection {k p : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z k)
    (hp : k.Coprime p) (D : Finset ℕ) (A : ℕ → ℂ) :
    ∑ d ∈ D, A d * ∑ j ∈ range k, z ^ (p*d*j) =
      (∑ d ∈ D with k ∣ d, A d) * k := by
  simp_rw [period hz hp]
  rw [sum_filter, sum_mul]
  simp [mul_ite, ite_mul]

theorem localSeries {t x : ℝ} (h₁ : 1 - t*x ≠ 0)
    (h₂ : 1 - x^2 ≠ 0) (h₃ : 1+x ≠ 0) :
    (1-x)/(1-t*x) * ((1-t^2*x^2)/(1-x^2)) = (1+t*x)/(1+x) := by
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h₁ h₂) h₃]
  ring

theorem phaseSum {ι : Type*} (S : Finset ι) (f : ι → ℂ) (a b w : ℂ) :
    ∑ c ∈ S, (w*a)*(w*b)*f c = w^2*(a*b)*∑ c ∈ S, f c := by
  rw [mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem decay (a b s : ℝ) :
    Real.exp ((1-a-b)*s) * (Real.exp (-(1-a)*s)*Real.exp (-(1-b)*s)) =
      Real.exp (-s) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end BOC.RationalTwist

#print axioms BOC.RationalTwist.period
#print axioms BOC.RationalTwist.projection
#print axioms BOC.RationalTwist.localSeries
#print axioms BOC.RationalTwist.phaseSum
#print axioms BOC.RationalTwist.decay
