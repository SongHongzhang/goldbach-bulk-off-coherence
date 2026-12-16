import Mathlib
namespace BOC.HeightCurlew
open Finset

theorem removeD {a d r : ℕ} (h : a.Coprime d) :
    Nat.gcd a (d*r) = Nat.gcd a r := by
  apply Nat.dvd_antisymm
  · exact (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((h.coprime_dvd_left (Nat.gcd_dvd_left a (d*r))).dvd_of_dvd_mul_left
        (Nat.gcd_dvd_right a (d*r))))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left _ _))

theorem disjoint {a e r : ℕ} (h : a.Coprime e) (u : a ∣ r) (v : e ∣ r) :
    a*e ∣ r := h.mul_dvd_of_dvd_of_dvd u v

theorem density (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p*q/(p*q)^3=1/(p^2*q^2) := by field_simp

theorem chooseStep (x y c : ℝ) (h : 0 ≤ x) (g : y ≤ c) :
    x*(1-c) ≤ x*(1-y) := by gcongr

theorem ordered (n : ℕ) (x : ℝ) (hl : x ≤ 1) :
    1-(n:ℝ)*x ≤ (1-x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have k := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hl)
    nlinarith [show (0:ℝ) ≤ n*x^2 by positivity]

theorem distinctLoss {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ℝ) (h : ∀ p ∈ s, w p ≤ M) : ∑ p ∈ s, w p ≤ s.card*M := by
  simpa using sum_le_sum h

theorem mass {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (e : ∀ i ∈ s, y i ≤ |x i|) :
    ∑ i ∈ s, y i ≤ ∑ i ∈ s, |x i| := sum_le_sum e

theorem shift (a b c u : ℝ) (x : c*u ≤ a) (y : b ≤ u) :
    (c-1)*u ≤ a-b := by nlinarith

#print axioms removeD
#print axioms disjoint
#print axioms density
#print axioms chooseStep
#print axioms ordered
#print axioms distinctLoss
#print axioms mass
#print axioms shift
end BOC.HeightCurlew
