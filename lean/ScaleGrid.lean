import Mathlib

namespace BOC.ScaleGrid
open Finset

open Polynomial

variable {ι : Type*} {s : Finset ι} {v : ι → ℝ}

theorem recover [DecidableEq ι] {p : ℝ[X]} (h : Set.InjOn v s) (hp : p.degree < s.card)
    (x : ℝ) : p.eval x = ∑ i ∈ s, p.eval (v i) * (Lagrange.basis s v i).eval x := by
  calc
    p.eval x = (Lagrange.interpolate s v fun i => p.eval (v i)).eval x :=
      congrArg (eval x) (Lagrange.eq_interpolate h hp)
    _ = _ := by simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]

theorem signed [DecidableEq ι] {p : ℝ[X]} (h : Set.InjOn v s) (hp : p.degree < s.card) (b : ℝ) :
    p.eval 0 - b*p.eval 1 =
      ∑ i ∈ s, ((Lagrange.basis s v i).eval 0 - b*(Lagrange.basis s v i).eval 1)
        * p.eval (v i) := by
  rw [recover h hp 0, recover h hp 1, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem cost (a c : ι → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (∑ i ∈ s, |a i - b*c i|) ≤ (∑ i ∈ s, |a i|) + b*∑ i ∈ s, |c i| := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simpa only [abs_mul, abs_of_nonneg hb] using abs_sub (a i) (b*c i)

theorem perturb (a r : ι → ℝ) {e : ℝ} (h : ∀ i ∈ s, |r i| ≤ e) :
    |∑ i ∈ s, a i*r i| ≤ (∑ i ∈ s, |a i|)*e := by
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem alternating (w t : ι → ℝ) (ha : ∀ i ∈ s, |t i| = 1)
    (hs : ∀ i ∈ s, 0 ≤ w i*t i) :
    (∑ i ∈ s, |w i|) = ∑ i ∈ s, w i*t i := by
  refine sum_congr rfl fun i hi => ?_
  calc
    |w i| = |w i*t i| := by rw [abs_mul, ha i hi, mul_one]
    _ = _ := abs_of_nonneg (hs i hi)

theorem necessary (w t : ι → ℝ) {r : ℝ}
    (he : ∑ i ∈ s, w i*t i = r) (ht : ∀ i ∈ s, |t i| ≤ 1) :
    |r| ≤ ∑ i ∈ s, |w i| := by
  rw [← he]
  simpa using perturb w t ht

theorem left {a b : ℝ} (hb : 0 < b) (ha : a < b) :
    (a+b)/(b-a) = (1+a/b)/(1-a/b) := by
  have h : 1-a/b ≠ 0 := by linarith [div_lt_one hb |>.mpr ha]
  have h' : b-a ≠ 0 := by linarith
  field_simp
  ring

theorem right {a b : ℝ} (hb : b < 1) (ha : a < b) :
    (2-a-b)/(b-a) = (1+(1-b)/(1-a))/(1-(1-b)/(1-a)) := by
  have h : 1-(1-b)/(1-a) ≠ 0 := by
    have : (1-b)/(1-a) < 1 := by rw [div_lt_one (by linarith : 0 < 1-a)]; linarith
    linarith
  have h' : b-a ≠ 0 := by linarith
  have h'' : 1-a ≠ 0 := by linarith
  rw [div_eq_div_iff h' h]
  field_simp
  ring

end BOC.ScaleGrid
#print axioms BOC.ScaleGrid.recover
#print axioms BOC.ScaleGrid.signed
#print axioms BOC.ScaleGrid.cost
#print axioms BOC.ScaleGrid.perturb
#print axioms BOC.ScaleGrid.alternating
#print axioms BOC.ScaleGrid.necessary
#print axioms BOC.ScaleGrid.left
#print axioms BOC.ScaleGrid.right
