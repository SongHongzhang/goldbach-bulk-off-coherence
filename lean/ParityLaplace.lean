import Mathlib

namespace BOC.ParityLaplace
open Complex
open scoped ComplexConjugate

theorem pair {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    GammaIntegral (s+t) * betaIntegral s t = Gamma s * Gamma t := by
  rw [Gamma_mul_Gamma_eq_betaIntegral hs ht, Gamma_eq_integral
    (show 0 < (s+t).re by rw [add_re]; exact add_pos hs ht)]

theorem block {ι : Type*} (I : Finset ι) (r a : ι → ℂ)
    (hr : ∀ i ∈ I, 0 < (r i).re) :
    (∑ i ∈ I, ∑ j ∈ I, a i * conj (a j) *
      (GammaIntegral (r i + conj (r j)) * betaIntegral (r i) (conj (r j)))) =
      ↑(normSq (∑ i ∈ I, a i * Gamma (r i))) := by
  rw [← mul_conj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [pair (hr i hi) (by simpa using hr j hj), Gamma_conj, map_mul]
  ring

theorem threshold {S C M O E e : ℝ} (hs : 0 < S) :
    S * (1 + E - O) - M < -C - e ↔
      (C + S - M + e) / S < O - E := by
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

end BOC.ParityLaplace
#print axioms BOC.ParityLaplace.pair
#print axioms BOC.ParityLaplace.block
#print axioms BOC.ParityLaplace.threshold
