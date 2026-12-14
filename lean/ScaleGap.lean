import Mathlib

namespace BOC.ScaleGap

open Finset
noncomputable section

def mask (m : ℕ) (t : ℝ) (x : ℂ) : ℂ :=
  (1-x)^m * (1+(2^(m+1)*(t:ℂ)-2)*x)

theorem zero (m : ℕ) (t : ℝ) : mask m t 0 = 1 := by simp [mask]

theorem center (m : ℕ) (t : ℝ) : mask m t (1/2) = t := by
  unfold mask
  rw [show (1:ℂ)-1/2 = 1/2 by norm_num, div_pow, one_pow, pow_succ]
  field_simp
  ring

theorem near {z : ℂ} (m : ℕ) (t : ℝ) (hz : ‖z‖ = 1)
    (hd : ‖1-z‖ ≤ 1/4) :
    ‖mask m t z‖ ≤ (1/4:ℝ)^m * (1+(2^(m+1)*|t|+2)) := by
  unfold mask
  rw [norm_mul, norm_pow]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hd m) _ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, hz, mul_one]
  apply add_le_add le_rfl
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem empty {v a b : ℕ} (ha : a*2 < v) (hb : b*2 < v) (hs : 0 < a+b) :
    ¬ v ∣ a+b := by
  intro h
  have := Nat.le_of_dvd hs h
  omega

theorem select {v a b : ℕ} (ha : a < v) (hb : b < v) (hs : 0 < a+b)
    (hd : v ∣ a+b) : a+b = v := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : k ≤ 1
  · interval_cases k <;> simp_all
  · have hh : v*2 ≤ v*k := Nat.mul_le_mul_left _ (by omega)
    omega

theorem combine (s : Finset ℕ) (hs : 0 ∈ s) (p : ℕ → ℂ) (hp : p 0 = 1)
    (r a : ℂ) (x : ℕ → ℂ)
    (hx : ∀ j ∈ s, x j = (if j = 0 then r else 0) - a*(1/2:ℂ)^j) :
    ∑ j ∈ s, p j*x j = r-a*∑ j ∈ s, p j*(1/2:ℂ)^j := by
  rw [sum_congr rfl (fun j hj => congrArg (p j * ·) (hx j hj))]
  simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', ite_eq_left hs, hp, one_mul]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem pair {ι : Type*} (s : Finset ι) (J : Finset ℕ)
    (c : ℕ → ℂ) (b z : ι → ℂ) :
    ∑ j ∈ J, c j * ((∑ i ∈ s, b i * z i ^ j) *
      (∑ k ∈ s, star (b k) * star (z k) ^ j)) =
    ∑ i ∈ s, ∑ k ∈ s, b i * star (b k) *
      (∑ j ∈ J, c j * (z i * star (z k)) ^ j) := by
  conv => rhs; rw [sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_pow]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

end

end BOC.ScaleGap
#print axioms BOC.ScaleGap.zero
#print axioms BOC.ScaleGap.center
#print axioms BOC.ScaleGap.near
#print axioms BOC.ScaleGap.empty
#print axioms BOC.ScaleGap.select
#print axioms BOC.ScaleGap.combine
#print axioms BOC.ScaleGap.pair
