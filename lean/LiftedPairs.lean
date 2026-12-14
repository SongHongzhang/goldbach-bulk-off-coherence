import Mathlib
open Finset

namespace BOC.LiftedPairs

/-- If q lifts conductors d and e and both quotient factors are coprime
to their original conductor, r=q/lcm(d,e) is coprime to the lcm. -/
theorem outside {d e q r : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : q = Nat.lcm d e * r)
    (h₁ : d.Coprime (q/d)) (h₂ : e.Coprime (q/e)) :
    (Nat.lcm d e).Coprime r := by
  have h₃ : r ∣ q/d := by
    obtain ⟨x,hx⟩ := Nat.dvd_lcm_left d e
    rw [h,hx,mul_assoc,Nat.mul_div_cancel_left _ hd]
    exact dvd_mul_left _ _
  have h₄ : r ∣ q/e := by
    obtain ⟨x,hx⟩ := Nat.dvd_lcm_right d e
    rw [h,hx,mul_assoc,Nat.mul_div_cancel_left _ he]
    exact dvd_mul_left _ _
  have h₅ := h₁.of_dvd_right h₃
  have h₆ := h₂.of_dvd_right h₄
  exact (h₅.mul_left h₆).of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem conductorRatio {x y L g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hL : 0 < L) (hg : g*L = x*y) :
    Real.sqrt (x*y)/L = g/Real.sqrt (x*y) := by
  rw [div_eq_div_iff hL.ne' (Real.sqrt_pos.mpr (mul_pos hx hy)).ne',
    Real.mul_self_sqrt (mul_pos hx hy).le, hg]

theorem coefficient {B P R X Y : ℝ} (hp : 0 < P) (hr : 0 < R)
    (hb : 0 ≤ B) (h : X ≤ P*Y) :
    B*X/(P*R)^2 ≤ B/P*(Y/R^2) := by
  calc
    _ ≤ B*(P*Y)/(P*R)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hb) (sq_nonneg _)
    _ = _ := by field_simp

theorem tensor {ι κ : Type*} (s : Finset ι) (k : Finset κ)
    (A : ι → ι → κ → ℂ) (X Y : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∑ q ∈ k, ‖A i j q‖ ≤ C*X i*Y j) :
    ‖∑ i ∈ s, ∑ j ∈ s, ∑ q ∈ k, A i j q‖ ≤
    C * (∑ i ∈ s, X i) * ∑ j ∈ s, Y j := by
  rw [mul_sum s X, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  exact (norm_sum_le _ _).trans (h i hi j hj)

theorem replace {x y u v : ℂ} :
    x*y-u*v = (x-u)*y+u*(y-v) := by ring

end BOC.LiftedPairs

#print axioms BOC.LiftedPairs.outside
#print axioms BOC.LiftedPairs.conductorRatio
#print axioms BOC.LiftedPairs.coefficient
#print axioms BOC.LiftedPairs.tensor
#print axioms BOC.LiftedPairs.replace
