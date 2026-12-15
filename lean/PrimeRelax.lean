import Mathlib

namespace BOC.PrimeRelax

open Finset

theorem density (σ x y : ℝ) (hs : |σ| = 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ 1-σ*x*y ∧ 1-σ*x*y ≤ 2 := by
  have h : |σ*x*y| ≤ 1 := by
    rw [abs_mul, abs_mul, hs, one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy
  rw [abs_le] at h
  constructor <;> linarith

theorem shifted {ι : Type*} [Fintype ι] (f g : ι → ℝ) (p : Equiv.Perm ι)
    (q a b : ℝ) (h : q = Fintype.card ι) (hf : ∑ i, f i = a)
    (hg : ∑ i, g i = b) :
    ∑ i, (q*f i-a)*(q*g (p i)-b) = q*(q*(∑ i, f i*g (p i))-a*b) := by
  calc
    _ = ∑ i, (q^2*(f i*g (p i)) - q*b*f i - q*a*g (p i) + a*b) := by
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, Equiv.sum_comp,
        hg, sum_const, card_univ, nsmul_eq_mul, ← h]
      ring

theorem weighted {ι : Type*} (s : Finset ι) (a r : ι → ℝ) :
    (∑ i ∈ s, ∑ k ∈ s, a i * a k * (r i * r k)) =
    (∑ i ∈ s, a i * r i)^2 := by
  rw [sq, sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem signCost (σ t r e : ℝ) (h : σ^2 = 1) :
    σ*((t - σ*r^2 + e)-t) = -r^2+σ*e := by
  linear_combination -r^2*h

theorem common (q d e a b : ℕ) (h : q ∣ d) (h' : q ∣ e)
    (ha : d ∣ a) (hb : e ∣ b) : q ∣ a+b :=
  dvd_add (dvd_trans h ha) (dvd_trans h' hb)

theorem shrink (T n H Q : ℝ) (hn : 0 < n) (hH : 0 < H)
    (hT : 0 < T) (hq : Q=n/(T*H^8)) :
    H^3 * Q * T / n = 1/H^5 := by
  rw [hq]
  field_simp

end BOC.PrimeRelax
#print axioms BOC.PrimeRelax.density
#print axioms BOC.PrimeRelax.shifted
#print axioms BOC.PrimeRelax.weighted
#print axioms BOC.PrimeRelax.signCost
#print axioms BOC.PrimeRelax.common
#print axioms BOC.PrimeRelax.shrink
