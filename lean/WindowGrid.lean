import Mathlib

open Finset
namespace BOC.WindowGrid

theorem translated (B V : Finset ℤ) :
    (V.biUnion fun t => B.image (fun b => b-t)).card ≤ V.card * B.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _t ∈ V, B.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

theorem sparse {X y z e a b : ℝ} (hx : 0 ≤ X)
    (hy : |y-z| ≤ a) (hz : |z-e| ≤ b) :
    X * |y-e| ≤ X * (a+b) :=
  mul_le_mul_of_nonneg_left ((abs_sub_le y z e).trans (add_le_add hy hz)) hx

theorem tails {ι : Type*} (S : Finset ι) (x w : ι → ℝ)
    {D : ℝ} (hd : ∀ i ∈ S, D ≤ w i) :
    D * ∑ i ∈ S, |x i| ≤ ∑ i ∈ S, w i * |x i| := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (abs_nonneg _)

theorem congruence {g q v e r : ℤ}
    (h : v + 2*(g*r)*q = g*e) : v = g*(e-2*r*q) := by
  linarith

theorem allModuli (P Q : Finset ℕ) (h : P ⊆ Q)
    (D : Finset ℕ) (a : ℕ → ℕ → ℝ)
    (hc : ∀ q ∈ P, ∀ d ∈ D, Nat.Coprime q d) :
    (∑ q ∈ P, (∑ d ∈ D, a q d)^2) ≤
      ∑ q ∈ Q, (∑ d ∈ D, if Nat.Coprime q d then a q d else 0)^2 := by
  calc
    _ = ∑ q ∈ P, (∑ d ∈ D, if Nat.Coprime q d then a q d else 0)^2 := by
      refine sum_congr rfl fun q hq => ?_
      congr 1
      exact sum_congr rfl fun d hd => by simp [hc q hq d hd]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem unionCost {Q H T Y R : ℝ} (hq : Q ≠ 0) (hy : Y = T*Q)
    (hr : R^2 = Y) : H * (T * (H^3*R) * H/Q) = H^5*R^3/Q^2 := by
  field_simp
  rw [show R^3 = R*(T*Q) by rw [pow_succ, hr, hy]; ring]
  ring

theorem budgets {a : ℝ} (h₁ : 3/8 < a) (h₂ : a < 1/2) :
    2*(1/2-a) < a ∧ (1/2-a)+1/4-a < 0 ∧
    3/4-2*a < 0 ∧ (1/2-a)/2 > 0 := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end BOC.WindowGrid
#print axioms BOC.WindowGrid.translated
#print axioms BOC.WindowGrid.sparse
#print axioms BOC.WindowGrid.tails
#print axioms BOC.WindowGrid.congruence
#print axioms BOC.WindowGrid.allModuli
#print axioms BOC.WindowGrid.unionCost
#print axioms BOC.WindowGrid.budgets
