import Mathlib
namespace BOC.HeightDunlin

open Finset

theorem exchange {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (P : ι → κ → Prop)
    [∀ i j, Decidable (P i j)] (a : ι → ℝ) (b : κ → ℝ) :
    ∑ i ∈ s, a i * (∑ j ∈ t with P i j, b j) =
      ∑ j ∈ t, b j * (∑ i ∈ s with P i j, a i) := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]

theorem divisors (d e n : ℕ) (hd : d ∣ n) (he : e ∣ n) :
    e ∣ n/d ↔ d ∣ n/e := by
  rw [Nat.dvd_div_iff_mul_dvd hd, Nat.dvd_div_iff_mul_dvd he, mul_comm]

theorem simple (p : ℝ) (hp : 2 < p) :
    1-1/p+1/(p-2)=1+2/(p*(p-2)) := by
  have h : 0 < p := by linarith
  have g : 0 < p-2 := by linarith
  field_simp
  ring

theorem repeated (p : ℝ) (hp : 2 < p) :
    (1-1/p)*(1+1/(p-2))=1+1/(p*(p-2)) := by
  have h : 0 < p := by linarith
  have g : 0 < p-2 := by linarith
  field_simp
  ring

theorem weight (p : ℝ) (hp : 2 < p) :
    p/(p-1)^2 * (1-1/p)^(-1:ℤ) = (p/(p-1))^3/p := by
  have h : 0 < p := by linarith
  have g : 0 < p-1 := by linarith
  have u : 0 < 1-1/p := by rw [sub_pos, div_lt_iff₀ h]; linarith
  rw [zpow_neg_one]
  field_simp

theorem boundary (x y s : ℝ) (h : 0 ≤ x) (he : y ≤ s) :
    x * (y+s) ≤ 2*x*s := by nlinarith

theorem retained (m t h q c : ℝ) (ht : t*q ≤ m*(h+c)) (hq : 0 < q)
    (he : q=2*h) : m/2 - m*c/q ≤ m-t := by
  subst q
  have hh : 0 < h := by linarith
  field_simp
  nlinarith

#print axioms exchange
#print axioms divisors
#print axioms simple
#print axioms repeated
#print axioms weight
#print axioms boundary
#print axioms retained
end BOC.HeightDunlin
