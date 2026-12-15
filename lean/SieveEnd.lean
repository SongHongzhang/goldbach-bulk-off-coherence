import Mathlib

namespace BOC.SieveEnd
open Finset

theorem telescope {ι : Type*} [DecidableEq ι] (s : Finset ι) (U I D : ι → ℝ)
    (hi : ∀ i, 0 ≤ I i) (hu : ∀ i, I i ≤ U i) (hd : ∀ i, U i-I i ≤ D i) :
    (∏ i ∈ s, U i) - ∏ i ∈ s, I i ≤
    ∑ i ∈ s, D i * ∏ j ∈ s.erase i, U j := by
  have hp : ∀ i, 0 ≤ U i := fun i => (hi i).trans (hu i)
  have hd' : ∀ i, 0 ≤ D i := fun i => le_trans (sub_nonneg.mpr (hu i)) (hd i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hs : (∑ i ∈ s, D i * ∏ j ∈ (insert a s).erase i, U j) =
        U a * ∑ i ∈ s, D i * ∏ j ∈ s.erase i, U j := by
      rw [mul_sum]
      refine sum_congr rfl fun i h => ?_
      have hh : i ≠ a := by rintro rfl; contradiction
      rw [erase_insert_of_ne hh.symm, prod_insert (by simp [ha])]
      ring
    rw [hs]
    have hh := mul_le_mul_of_nonneg_left ih (hp a)
    have ha' := mul_le_mul_of_nonneg_right (hd a)
      (prod_nonneg (s := s) fun i _ => hi i)
    have hc := mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (s := s) (fun i _ => hi i) fun i _ => hu i) (hd' a)
    linarith

theorem independent {p : ℝ} (hp : 2 < p) :
    (1-2/p)/(1-1/p)^2 = 1-1/(p-1)^2 := by
  have h : 1-1/p ≠ 0 := sub_ne_zero.mpr (by rw [ne_eq, eq_div_iff (by linarith : p ≠ 0)]; linarith)
  have h' : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem shared {p : ℝ} (hp : 2 < p) :
    (1-1/p)/(1-1/p)^2 = (1-1/(p-1)^2)*((p-1)/(p-2)) := by
  have h : 1-1/p ≠ 0 := sub_ne_zero.mpr (by rw [ne_eq, eq_div_iff (by linarith : p ≠ 0)]; linarith)
  have h' : p-1 ≠ 0 := by linarith
  have h'' : p-2 ≠ 0 := by linarith
  field_simp
  ring

theorem two : (1-1/2:ℝ)/(1-1/2)^2 = 2 := by norm_num

theorem smallProduct {m r : ℕ} (hr : r ≤ m) (a : ℕ → ℝ) (ha : Monotone a) :
    m*(∑ i ∈ range r, a i) ≤ r*(∑ i ∈ range m, a i) := by
  have h₀ : ∑ i ∈ range r, a i ≤ r*a r := by
    simpa using sum_le_card_nsmul (range r) a (a r) fun i hi => ha (mem_range.mp hi).le
  have h₁ : ((m-r : ℕ) : ℝ)*a r ≤ ∑ i ∈ Ico r m, a i := by
    have h := sum_le_sum (s := Ico r m) (f := fun _ => a r) (g := a)
      fun i hi => ha (mem_Ico.mp hi).1
    simpa using h
  rw [← sum_range_add_sum_Ico a hr]
  have h₂ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (m-r) : 0 ≤ ((m-r : ℕ) : ℝ))
  rw [Nat.cast_sub hr] at h₁ h₂
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

theorem tails {ι : Type*} (s : Finset ι) (v : ι → ℕ) {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ s, z ^ v i) ≤ s.card := by
  simpa using sum_le_sum (s := s) (f := fun i => z ^ v i) (g := fun _ => (1:ℝ))
    fun i _ => pow_le_one₀ h.1 h.2

theorem calibrate {H V s : ℝ} (h : H ≠ 0) (hv : V ≠ 0) :
    (H^2*V^2)⁻¹ * (H^2 * (V^2*s)) = s := by field_simp

end BOC.SieveEnd
#print axioms BOC.SieveEnd.telescope
#print axioms BOC.SieveEnd.independent
#print axioms BOC.SieveEnd.shared
#print axioms BOC.SieveEnd.two
#print axioms BOC.SieveEnd.smallProduct
#print axioms BOC.SieveEnd.tails
#print axioms BOC.SieveEnd.calibrate
