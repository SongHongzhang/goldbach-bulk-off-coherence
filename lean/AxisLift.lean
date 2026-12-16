import Mathlib

namespace BOC.AxisLift
open Polynomial Finset

variable {K : Type*} [Field K]

theorem localKernel (H F R Q : K[X]) (a : K)
    (h : H = F*(X-C a)) (r : R = Q*(X-C a)) : H ∣ R*F := by
  exact ⟨Q, by rw [h,r]; ring⟩

theorem rootFactor {R : K[X]} {a : K} (h : R.eval a = 0) :
    ∃ Q : K[X], R = Q*(X-C a) := by
  obtain ⟨Q, he⟩ := dvd_iff_isRoot.mpr h
  exact ⟨Q, by rw [he,mul_comm]⟩

theorem seriesStep {H F : K[X]} {a : K} (h : H = F*(X-C a)) (i : ℕ) :
    F.coeff i = H.coeff (i+1) + a*F.coeff (i+1) := by
  rw [h,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C]
  ring

theorem cost (a d g : ℕ) (h : g ≤ d) :
    min a (d-g) + g = min a d + min (d-a) g := by omega

theorem phase (x p t i c : ℤ) :
    t*(x-p) + i*(p-c) = t*x + (i-t)*p - i*c := by ring

theorem reverse {p q x y : ℤ} (h : x-p = y-q) (hp : p < q) :
    -y < -x := by omega

theorem under {g m w : ℕ} (h : g ≤ m) : g * min w m ≤ m * min w g := by
  rcases le_total g w with hg|hg
  · rw [min_eq_right hg, mul_comm m]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)
  · rw [min_eq_left hg, min_eq_left (hg.trans h)]
    exact Nat.mul_le_mul_right _ h

theorem expand {ι : Type*} (S : Finset ι) (g : ι → ℕ) (m w c u : ℕ)
    (h : ∀ i ∈ S, g i ≤ m) (hs : ∑ i ∈ S, g i = c*u) :
    c*u * min w m ≤ m * ∑ i ∈ S, min w (g i) := by
  rw [← hs, sum_mul, mul_sum]
  exact sum_le_sum fun i hi => under (h i hi)

#print axioms localKernel
#print axioms rootFactor
#print axioms seriesStep
#print axioms cost
#print axioms phase
#print axioms reverse
#print axioms under
#print axioms expand

end BOC.AxisLift
