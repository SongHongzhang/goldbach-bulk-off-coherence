import Mathlib

noncomputable section
namespace BOC.CycleWeight
open Finset

theorem preserve {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (w : ι → ℂ) (f : ℂ → ℂ) :
    ∑ i, f (w (σ i)) = ∑ i, f (w i) :=
  Equiv.sum_comp σ (fun i => f (w i))

theorem steps (x : ℕ → ℝ) (m : ℕ) {δ : ℝ}
    (h : ∀ i < m, |x (i+1)-x i| ≤ δ) :
    (x m-x 0)^2 + ∑ i ∈ range m, (x (i+1)-x i)^2 ≤
      (x m-x 0)^2 + m*δ^2 := by
  apply add_le_add_right
  calc
    _ ≤ ∑ _ ∈ range m, δ^2 := by
      apply sum_le_sum
      intro i hi
      simpa using pow_le_pow_left₀ (abs_nonneg _) (h i (mem_range.mp hi)) 2
    _ = _ := by simp

theorem equalStep {m u : ℝ} (hm : 0 < m) :
    u^2+m*(2*u/m)^2 = u^2*(1+4/m) := by
  field_simp
  ring

theorem drop {v u : ℝ} : (1-u)^2*v - v = -2*u*v+u^2*v := by ring

theorem cost {c R : ℝ} (hr : 0 < R) :
    let u := c/(2*R)
    2*u*R=c ∧ u^2*R=c^2/(4*R) := by
  dsimp
  constructor
  · field_simp
  · field_simp
    ring

theorem reversal {a b c d : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b-c*d ≤ (a-min a c)*b + a*(b-min b d) := by
  have h := mul_le_mul (min_le_right a c) (min_le_right b d) (le_min hb hd) hc
  nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left a c))
    (sub_nonneg.mpr (min_le_left b d))]

theorem ceiling {x y u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) (h0 : 0 ≤ v) (hm : 0 ≤ M)
    (ha : x ≤ M) (hb : y ≤ M) :
    u*v-x*y ≤ M*((M-x)+(M-y)) := by
  have h := mul_le_mul hu hv h0 hm
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem modulus {a b : ℝ} {z : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ‖z‖ = 1) :
    |b-a| ≤ ‖(b:ℂ)-z*(a:ℂ)‖ := by
  have h := abs_norm_sub_norm_le ((b:ℂ)) (z*(a:ℂ))
  simpa [norm_mul, hz, abs_of_nonneg ha, abs_of_nonneg hb] using h

theorem transfer {x y z ε η : ℝ}
    (hc : -ε + 2*η ≤ y) (hu : y-x ≤ η) (he : x-z ≤ η) : -ε ≤ z := by
  linarith

end BOC.CycleWeight
#print axioms BOC.CycleWeight.preserve
#print axioms BOC.CycleWeight.steps
#print axioms BOC.CycleWeight.equalStep
#print axioms BOC.CycleWeight.drop
#print axioms BOC.CycleWeight.cost
#print axioms BOC.CycleWeight.reversal
#print axioms BOC.CycleWeight.ceiling
#print axioms BOC.CycleWeight.modulus
#print axioms BOC.CycleWeight.transfer
