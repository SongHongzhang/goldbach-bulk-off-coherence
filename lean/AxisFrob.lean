import Mathlib

namespace BOC.AxisFrob

theorem doubleIndex (x L i : ℕ) (hi : i ≤ L) :
    2^i * x = 2^L ↔ x = 2^(L-i) := by
  have h : (2 : ℕ)^L = 2^i * 2^(L-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [h]
  exact mul_right_inj' (by positivity)

theorem center {K : Type*} [CommRing K] [CharP K 2] (x : K) (L : ℕ) :
    (1-x) * (∏ i ∈ Finset.range L, (1-x^(2^i))) = 1-x^(2^L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← sq, sub_pow_char, one_pow, pow_succ 2 L, pow_mul]

theorem recur {K : Type*} [CommRing K] (f : ℕ → K) (L : ℕ) :
    (∏ i ∈ Finset.range L, f (i+1)) * f 0 =
      (∏ i ∈ Finset.range L, f i) * f L := by
  rw [← Finset.prod_range_succ', ← Finset.prod_range_succ]

theorem single {K : Type*} [CommRing K] (z : K) (f : ℕ → K) (L : ℕ) :
    (∏ i ∈ Finset.range (L+1), (z - f i)) =
      (∏ i ∈ Finset.range L, (z - f i)) * z -
      (∏ i ∈ Finset.range L, (z - f i)) * f L := by
  rw [Finset.prod_range_succ, mul_sub]

theorem unitDiff {K : Type*} [CommRing K] (x : K) :
    3*x - x = 2*x := by ring

theorem direction (l x a b : ℤ) :
    2*(l*x) - a - b = 2*l*x - (a+b) := by ring

theorem scale {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (x a b : ℝ) :
    (2*(l*x)-a-b)/(2*l*u) = (x-(a+b)/(2*l))/u := by
  field_simp
  ring

theorem twoHalves (a b : ℕ) (h : a ≤ b) : a+(b-a) = b := Nat.add_sub_of_le h

#print axioms doubleIndex
#print axioms center
#print axioms recur
#print axioms single
#print axioms unitDiff
#print axioms direction
#print axioms scale
#print axioms twoHalves

end BOC.AxisFrob
