import Mathlib

namespace BOC.HeightLoon

open Finset

theorem pairCount (u e r : ℝ) :
    e * (r*(u+1)^2+(e-r)*u^2) = (u*e+r)^2+r*(e-r) := by ring

theorem twoLevels (b M k : ℝ) :
    let y := if b ≤ M/2 then b else b-M/2
    (k*b)*(M*k-k*b) - (k*y)*(M*k/2-k*y) =
      k^2*(M/2)*min b (M-b) := by
  dsimp
  split
  next h => rw [min_eq_left (by linarith : b ≤ M-b)]; ring
  next h => rw [min_eq_right (by linarith : M-b ≤ b)]; ring

theorem primeCase (q : ℝ) (h : 1 < q) :
    (q^2-1)/(q-1)=q+1 := by
  apply (div_eq_iff (by linarith : q-1 ≠ 0)).mpr
  ring

theorem divisorTail (j : ℝ) (hj : 1 < j) :
    1/j^2 ≤ 1/(j-1)-1/j := by
  have h0 : 0 < j := by linarith
  have h1 : 0 < j-1 := by linarith
  field_simp
  nlinarith

theorem weightedError {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (A B : ℝ) (hb : 0 < B) (hw : B ≤ ∑ i ∈ S, w i)
    (ha : 0 ≤ A) (hf : ∑ i ∈ S, w i * f i ≤ A * B) :
    (∑ i ∈ S, w i * f i)/(∑ i ∈ S, w i) ≤ A :=
  (div_le_iff₀ (hb.trans_le hw)).mpr (hf.trans (mul_le_mul_of_nonneg_left hw ha))

theorem squareTail (a m c L w e : ℝ) (hm : 0 < m) (ha : 0 < a)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (h : w ≤ L^4 / a^4)
    (he : e ≤ c*a^2/m^2) : w*e ≤ c*L^4/m^2 * (1/a^2) := by
  calc
    _ ≤ (L^4/a^4)*(c*a^2/m^2) :=
      (mul_le_mul_of_nonneg_left he hw).trans (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := by field_simp

#print axioms pairCount
#print axioms twoLevels
#print axioms primeCase
#print axioms divisorTail
#print axioms weightedError
#print axioms squareTail

end BOC.HeightLoon
