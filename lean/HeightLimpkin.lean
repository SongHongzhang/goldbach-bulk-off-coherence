import Mathlib
namespace BOC.HeightLimpkin

open Finset
theorem bitStep (p a b : ℕ) (h : 5 ≤ p) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a+1)%p = b%p ↔ a=0 ∧ b=1 := by
  rw [Nat.mod_eq_of_lt (show a+1 < p by omega), Nat.mod_eq_of_lt (show b < p by omega)]
  omega

theorem wrongStep (p a b : ℕ) (h : 5 ≤ p) (ha : a ≤ 1) (hb : b ≤ 1) :
    (2*a+1)%p ≠ (2*b)%p ∧ (a+2)%p ≠ b%p := by
  rw [Nat.mod_eq_of_lt (show 2*a+1 < p by omega), Nat.mod_eq_of_lt (show 2*b < p by omega),
      Nat.mod_eq_of_lt (show a+2 < p by omega), Nat.mod_eq_of_lt (show b < p by omega)]
  omega

theorem levels {ι : Type*} [DecidableEq ι] (x d : Finset ι) (r : ℕ)
    (h : Disjoint x d) (h1 : r ≤ x.card) (h2 : (x ∪ d).card ≤ r+1)
    (hd : d.Nonempty) : x.card=r ∧ d.card=1 := by
  rw [card_union_of_disjoint h] at h2
  have := card_pos.mpr hd
  omega

theorem signChange {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι) (hp : p ∉ s) (w : ι → ℤ) (hw : ∀ i, w i ^ 2 = 1) :
    (∏ i ∈ s, w i) * (∏ i ∈ insert p s, w i) = w p := by
  rw [prod_insert hp, ← mul_assoc, mul_comm _ (w p), mul_assoc, ← sq, ← prod_pow]
  simp [hw]

theorem ratio (m r u v t : ℝ) (ha : (m-r)*u=m*t)
    (hb : (r+1)*v=m*t) :
    (m-r)*(r+1)*(u+v)=m*(m+1)*t := by
  linear_combination (r+1)*ha + (m-r)*hb

theorem compressed {ι : Type*} (s : Finset ι) (f w : ι → ℝ)
    (h : ∀ i ∈ s, w i * f i = -|f i|) (t b : ℝ) :
    b + t * ∑ i ∈ s, w i * f i = b-t*∑ i ∈ s, |f i| := by
  rw [sum_congr rfl h, sum_neg_distrib]
  ring

theorem lower (a b c g : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : g ≤ a-b*c) : g ≤ a := by
  linarith [mul_nonneg hb hc]

theorem evenRatio (j : ℝ) (hj : 0 < j) :
    (j+1)*j/((2*j)*(2*j+1)) = 1/4+1/(4*(2*j+1)) := by
  field_simp
  ring

theorem oddRatio (j : ℝ) (hj : 0 ≤ j) :
    (j+1)^2/((2*j+1)*(2*j+2)) = 1/4+1/(4*(2*j+1)) := by
  field_simp
  ring

#print axioms bitStep
#print axioms wrongStep
#print axioms levels
#print axioms signChange
#print axioms ratio
#print axioms compressed
#print axioms lower
#print axioms evenRatio
#print axioms oddRatio
end BOC.HeightLimpkin
