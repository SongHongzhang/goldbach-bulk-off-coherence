import Mathlib

namespace BOC.CapSwap
open Finset

theorem localFree {p : ℝ} (hp : 1 < p) :
    p/(p-1)*(1-1/(p-1)) = 1-1/(p-1)^2 := by
  have : p - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem localHit {p : ℝ} (hp : 1 < p) :
    p/(p-1) = 1+(p-1)/(p-1)^2 := by
  have : p - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem localFixed {p : ℝ} (hp : 1 < p) :
    1/(p-1)*(1-(-1)/(p-1)) = p/(p-1)^2 := by
  have : p - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem balance {ι : Type*} (s : Finset ι) (a b r w : ι → ℝ) (k c : ℝ)
    (hb : ∀ i ∈ s, b i = a i + c*a i*(k*r i - w i)) :
    (∑ i ∈ s, (b i - a i)) =
      c*(k*(∑ i ∈ s, a i*r i) - ∑ i ∈ s, a i*w i) := by
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i hi => by rw [hb i hi]; ring

theorem cap {a c t k m : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hk : t ≤ k) (ht : -1 ≤ c*t) (hm : a+c*a*k ≤ m) :
    0 ≤ a+c*a*t ∧ a+c*a*t ≤ m := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ht ha]
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (mul_nonneg hc ha))).trans hm

theorem drop {a c k w : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hw : 0 ≤ w) (hk : k ≤ w/2) :
    c*(w/2)*(a*w) ≤ a*w-(a+c*a*(k-w))*w := by
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ c*a*w by positivity)
  linarith

end BOC.CapSwap
#print axioms BOC.CapSwap.localFree
#print axioms BOC.CapSwap.localHit
#print axioms BOC.CapSwap.localFixed
#print axioms BOC.CapSwap.balance
#print axioms BOC.CapSwap.cap
#print axioms BOC.CapSwap.drop
