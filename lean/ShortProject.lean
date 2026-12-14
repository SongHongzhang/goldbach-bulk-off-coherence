import Mathlib

noncomputable section
namespace BOC.ShortProject
open Finset

theorem sieve {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    (∑ t ∈ s.powerset, (-1 : ℝ)^t.card * ∏ p ∈ s \ t, (1+a p)) =
    ∏ p ∈ s, a p := by
  simpa using (prod_sub (fun i => 1+a i) (fun _ => (1 : ℝ)) s).symm

theorem shared {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (i : ι) (hi : i ∈ s) (hz : a i = 0) :
    (∑ t ∈ s.powerset, (-1 : ℝ)^t.card * ∏ p ∈ s \ t, (1+a p)) = 0 := by
  rw [sieve]
  exact prod_eq_zero hi hz

theorem signed {ι : Type*} (s : Finset ι) (a x y : ι → ℝ) (C : ℝ)
    (he : ∀ i ∈ s, |x i-y i| ≤ C) :
    |(∑ i ∈ s, a i*x i) - ∑ i ∈ s, a i*y i| ≤ (∑ i ∈ s, |a i|)*C := by
  rw [← sum_sub_distrib, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (he i hi) (abs_nonneg _)

theorem divisorBudget (N : ℕ) :
    (∑ e ∈ range (N+1), e*(N/e)) ≤ N^2 := by
  rw [sum_range_succ']
  simp only [zero_mul, add_zero]
  calc
    _ ≤ ∑ _i ∈ range N, N := sum_le_sum (fun i _ => Nat.mul_div_le N (i+1))
    _ = N^2 := by simp [sq]

theorem evenStep (x y : ℝ) : 2*((x+y)/2) = x+y := by ring

theorem budget {H Q L : ℝ} (h : 0 < H) (hq : 0 ≤ Q) (hQ : Q ≤ 3*H^2)
    (hL : H^8 ≤ L) : H^2*Q^2/L ≤ 9/H^2 := by
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  rw [div_le_div_iff₀ hpos (by positivity)]
  calc
    _ ≤ H^2*(3*H^2)^2*H^2 := by gcongr
    _ = 9*H^8 := by ring
    _ ≤ 9*L := by gcongr

end BOC.ShortProject
#print axioms BOC.ShortProject.sieve
#print axioms BOC.ShortProject.shared
#print axioms BOC.ShortProject.signed
#print axioms BOC.ShortProject.divisorBudget
#print axioms BOC.ShortProject.evenStep
#print axioms BOC.ShortProject.budget
