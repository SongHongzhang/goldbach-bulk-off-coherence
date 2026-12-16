import Mathlib

namespace BOC.HeightOnce

open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def Φ (x : ι → ℝ) : ℝ := ∑ i, ∑ j, |x i - x j|

theorem perm (x : ι → ℝ) (p q : Equiv.Perm ι) :
    ∑ i, ∑ j, |x (p i) - x (q j)| = Φ x := by
  unfold Φ
  calc
    _ = ∑ i, ∑ j, |x (p i) - x j| := by
      apply sum_congr rfl
      intro i _
      exact Equiv.sum_comp q (fun j => |x (p i) - x j|)
    _ = _ := Equiv.sum_comp p (fun i => ∑ j, |x i - x j|)

theorem four (a b c d : ℝ) :
    |(a+b)/2 - (c+d)/2| ≤
      (|a-c|+|a-d|+|b-c|+|b-d|)/4 := by
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (a-c), neg_le_abs (a-d), neg_le_abs (b-c), neg_le_abs (b-d)]
  linarith [le_abs_self (a-c), le_abs_self (a-d), le_abs_self (b-c), le_abs_self (b-d)]

theorem diagonal (a b : ℝ) :
    |(a+b)/2 - (a+b)/2| + |a-b|/2 =
      (|a-a|+|a-b|+|b-a|+|b-b|)/4 := by
  rw [abs_sub_comm b a]
  simp only [sub_self, abs_zero]
  ring

theorem drop (x : ι → ℝ) (p q : Equiv.Perm ι) :
    Φ (fun i => (x (p i)+x (q i))/2) + (∑ i, |x (p i)-x (q i)|)/2 ≤ Φ x := by
  classical
  have bound (i j : ι) :
      |(x (p i)+x (q i))/2 - (x (p j)+x (q j))/2| +
        (if i = j then |x (p i)-x (q i)|/2 else 0) ≤
      (|x (p i)-x (p j)|+|x (p i)-x (q j)|+
       |x (q i)-x (p j)|+|x (q i)-x (q j)|)/4 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact (diagonal _ _).le
    rw [ite_eq_right h, add_zero]
    exact four _ _ _ _
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => bound i j
  simp only [sum_add_distrib, ← sum_div, sum_ite_eq, mem_univ, ite_true, perm] at h
  change (∑ i, ∑ j, |(x (p i)+x (q i))/2 - (x (p j)+x (q j))/2|) + _ ≤ _
  linarith

theorem tilt (a b t : ℝ) :
    (1+t)/2*a + (1-t)/2*b - (a+b)/2 = t/2*(a-b) := by ring

theorem chain (d v w e r s : ℝ) (hd : 0 ≤ d)
    (a : v + r/2 ≤ w) (b : e ≤ d*r/2 + d*(s-w)) :
    e ≤ d*(s-v) := by nlinarith

theorem complement (m a b : ℝ) : (m-a)-(m-b)= -(a-b) := by
  ring

theorem gap (ε : ℝ) (he : 0 < ε) (m : ℝ) (h : 100 ≤ m*ε^2) :
    4*m ≤ (m*ε/2)^2 := by
  have hm : 0 ≤ m := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ m*ε^2)
    (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h hm]

#print axioms perm
#print axioms four
#print axioms diagonal
#print axioms drop
#print axioms tilt
#print axioms chain
#print axioms complement
#print axioms gap
end BOC.HeightOnce
