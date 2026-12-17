import Mathlib

namespace BOC.HeightKakariki

open Finset

theorem energy {α β : Type*} (s : Finset α) (t : Finset β)
    (w : α → ℝ) (f : α → β → ℝ) :
    (∑ x ∈ s, w x * (∑ i ∈ t, f x i)^2) =
    ∑ i ∈ t, ∑ j ∈ t, ∑ x ∈ s, w x * (f x i * f x j) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by rw [mul_comm (f x j)]

theorem centered (a b h : ℝ) :
    (a-h)*(b-h)=a*b-h*a-h*b+h^2 := by ring

theorem primeChange (p : ℝ) (hp : 2 ≤ p) :
    1/(p-1)-1/p = 1/(p*(p-1)) := by
  have h : 0 < p := by linarith
  have k : 0 < p-1 := by linarith
  field_simp
  ring

theorem mass (allPairs marked light weight ε : ℝ)
    (hm : (1/2+ε)*(marked-light) + light/2 ≤ weight)
    (hw : weight ≤ (1/2+ε/4)*allPairs) (hl : light ≤ allPairs/4)
    (he : 0 < ε) :
    ε/2*allPairs ≤ (1/2+ε)*(allPairs-marked) := by
  nlinarith [mul_le_mul_of_nonneg_left hl he.le]

theorem restricted (f r h a d : ℝ) (ha : |f-h*r| ≤ d) (hl : a ≤ r)
    (hh : 0 ≤ h) : h*a-d ≤ f := by
  rw [abs_le] at ha
  nlinarith

theorem comparison (x y m e : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y)
    (he : 0 ≤ e) (hc : x^2 ≤ y*m) (hm : y*m ≤ e^2) : x ≤ e := by
  nlinarith

#print axioms energy
#print axioms centered
#print axioms primeChange
#print axioms mass
#print axioms restricted
#print axioms comparison

end BOC.HeightKakariki
