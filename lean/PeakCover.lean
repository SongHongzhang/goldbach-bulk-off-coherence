import Mathlib

noncomputable section
namespace BOC.PeakCover
open Finset

theorem weightedCover {α β : Type*} [DecidableEq β] (A : Finset α)
    (B : Finset β) (label : α → β) (f : α → ℝ) (g : β → ℝ)
    (hl : ∀ i ∈ A, label i ∈ B)
    (hf : ∀ j ∈ B, (∑ i ∈ A with label i = j, f i) ≤ g j) :
    ∑ i ∈ A, f i ≤ ∑ j ∈ B, g j := by
  refine le_trans ?_ (sum_le_sum hf)
  simp_rw [sum_filter]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i hi => by simp [hl i hi])

theorem halfCost (h z c g m : ℝ) (hm : z + g - c ≤ m) :
    Real.exp ((h-m)/2) ≤ Real.exp ((h-z+c)/2) * Real.exp (-g/2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem tilt {ι : Type*} (s : Finset ι) (cost : ι → ℝ) :
    (∑ A ∈ s.powerset, Real.exp (-(∑ i ∈ A, cost i)/2)) ≤
       Real.exp (∑ i ∈ s, Real.exp (-cost i/2)) := by
  have he : (∑ A ∈ s.powerset, Real.exp (-(∑ i ∈ A, cost i)/2)) =
      ∏ i ∈ s, (1 + Real.exp (-cost i/2)) := by
    rw [prod_one_add]
    refine sum_congr rfl (fun A _ => ?_)
    rw [← sum_neg_distrib, sum_div, Real.exp_sum]
  rw [he, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => by linarith [Real.add_one_le_exp (Real.exp (-cost i/2))])

theorem ratio {N M A B E : ℝ} (hN : Real.exp (M-E) ≤ N)
    (hA : A ≤ Real.exp (M/2+E)) (hB : B ≤ M/2 - 2*E) :
    A ≤ N * Real.exp (-B) := by
  refine hA.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem second (b d x : ℝ) :
    let u := d - (b*d+d^2/2)*x
    1 - u*x + (u*x)^2/2 - (1-d*x+(b*d+d^2)*x^2) =
      x^3*(b*d+d^2/2)*(-d+(b*d+d^2/2)*x/2) := by
  dsimp
  ring

end BOC.PeakCover
#print axioms BOC.PeakCover.weightedCover
#print axioms BOC.PeakCover.halfCost
#print axioms BOC.PeakCover.tilt
#print axioms BOC.PeakCover.ratio
#print axioms BOC.PeakCover.second
