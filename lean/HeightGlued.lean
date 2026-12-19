import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq

namespace BOC.HeightGlued

theorem glue (I : Type) [Fintype I] (f g : I → ℤ) (a : I → ℤ)
    (h : ∀ i, f i + g i ≡ 0 [ZMOD 5]) :
    (∑ i, a i * f i) + (∑ i, a i * g i) ≡ 0 [ZMOD 5] := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  simp only [Int.modEq_zero_iff_dvd] at h ⊢
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _

theorem splitObstruction (x y : ℤ) (h : ¬ (x ≡ 0 [ZMOD 5])) :
    ¬ (∀ a b : ℤ, a*x + b*y ≡ 0 [ZMOD 5]) := by
  intro hc
  exact h (by simpa using hc 1 0)

theorem short (I : Type) (S : Finset I) (a c : I → ℝ) (M : ℝ)
    (ha : ∀ i ∈ S, -M ≤ a i ∧ a i ≤ M) (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1) :
    ∑ i ∈ S, a i * c i ≤ S.card * M := by
  have h : (∑ i ∈ S, a i * c i) ≤ ∑ _i ∈ S, M := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := ha i hi
    obtain ⟨h₃,h₄⟩ := hc i hi
    nlinarith
  simpa using h

theorem fold (x y t : ℝ) (h : t^2 = 1) :
    (x+t*y)^2 - x^2-y^2 = t*(2*x*y) := by
  linear_combination y^2*h

theorem signChoice (c : ℝ) : ∃ t : ℝ, t^2=1 ∧ t*c ≤ 0 := by
  by_cases h : c ≤ 0
  · exact ⟨1,by norm_num,by simpa⟩
  · exact ⟨-1,by norm_num,by linarith⟩

theorem step (I : Type) (S : Finset I) (u v : I → ℝ) (t : ℝ)
    (ht : t^2=1) (hc : t*(∑ i ∈ S, u i*v i) ≤ 0) :
    (∑ i ∈ S, (u i+t*v i)^2) ≤ (∑ i ∈ S, (u i)^2) + ∑ i ∈ S, (v i)^2 := by
  have e : ∀ i, (u i+t*v i)^2 = (u i)^2 + (v i)^2 + 2*t*(u i*v i) := by
    intro i
    linear_combination v i ^ 2 * ht
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem pairBound (x y : ℝ) : (2*x*y)^2 ≤ (x^2+y^2)^2 := by
  nlinarith [sq_nonneg (x^2-y^2)]

theorem twoSigns (a b c d : ℝ) :
    (a+c)*(b-d) - (a-c)*(b+d) = 2*(b*c-a*d) := by ring

#print axioms glue
#print axioms splitObstruction
#print axioms short
#print axioms fold
#print axioms signChoice
#print axioms step
#print axioms pairBound
#print axioms twoSigns

end BOC.HeightGlued
