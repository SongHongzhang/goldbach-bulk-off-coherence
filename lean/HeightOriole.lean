import Mathlib

namespace BOC.HeightOriole

open Finset

theorem cross (t x y z w : ℚ) :
    (t+x-w)*(t+z-y)-(t+x-y)*(t+z-w) = (x-z)*(w-y) := by ring

theorem expansion (a x y : ℚ) (hy : y ≠ 0) (l : ℕ) :
    (x+y)*a/y * ∑ i ∈ range l, (-x/y)^i + a*(-x/y)^l = a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    calc
      _ = (x+y)*a/y * ∑ i ∈ range l, (-x/y)^i + a*(-x/y)^l := by
        field_simp
        ring
      _ = a := ih

theorem decay (r : ℕ) (hr : 0 < r) (q B : ℝ) (hq : 0 ≤ q) (s : ℕ → ℝ)
    (h : ∀ i, i < r → s i ≤ B) (step : ∀ i, s (i+r) ≤ q * s i) (i : ℕ) :
    s i ≤ B*q^(i/r) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < r
    · simpa [Nat.div_eq_of_lt hi] using h i hi
    have he : i-r+r=i := by omega
    have hd : i/r=(i-r)/r+1 := by
      simpa only [he] using Nat.add_div_right (i-r) hr
    have hh := step (i-r)
    rw [he] at hh
    rw [hd, pow_succ]
    exact hh.trans ((mul_le_mul_of_nonneg_left (ih (i-r) (by omega)) hq).trans_eq (by ring))

theorem productBound (k r : ℕ) (B q : ℝ) (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i)
    (h : ∀ i, s i ≤ B*q^(i/r)) :
    ∏ i ∈ range k, s i ≤ B^k*q^(∑ i ∈ range k, i/r) := by
  calc
    _ ≤ ∏ i ∈ range k, B*q^(i/r) :=
      Finset.prod_le_prod₀ (fun i _ => hs i) (fun i _ => h i)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]

theorem exponentBound (r a b : ℕ) (hb : b ≤ r) :
    (r*a+b)^2 + r*r*a ≤ r*(r*a+b)+2*r*(a*b)+r*r*a*a := by
  nlinarith [Nat.mul_le_mul_left b hb]

theorem oddClear (d h z q : ℕ) (hd : d ∣ h) :
    d*z ∣ h*(z*q) := by
  rw [← Nat.mul_assoc]
  obtain ⟨w, rfl⟩ := hd
  exact ⟨w*q, by ring⟩

#print axioms cross
#print axioms expansion
#print axioms decay
#print axioms productBound
#print axioms exponentBound
#print axioms oddClear

end BOC.HeightOriole
