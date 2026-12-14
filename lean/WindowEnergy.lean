import Mathlib

namespace BOC.WindowEnergy
open Finset

noncomputable def f (x : ℝ) : ℝ := (2/5) * max 0 (-x)

theorem step (x : ℝ) (hx : x ≤ 1) :
    (if x ≤ 0 then (7:ℝ)/5 else 0) ≤ 1 - x - f x + f (2*x^2-1) := by
  have hp := le_max_left (0:ℝ) (-(2*x^2-1))
  unfold f
  split_ifs with hx0
  · rw [max_eq_right (neg_nonneg.mpr hx0)]
    rcases le_total (-x) (3/4) with hu|hu
    · nlinarith [le_max_right (0:ℝ) (-(2*x^2-1))]
    · linarith
  · rw [max_eq_left (neg_nonpos.mpr (le_of_not_ge hx0))]
    linarith

theorem changes (x : ℕ → ℝ) (n : ℕ) (hx : ∀ j, x j ≤ 1)
    (hr : ∀ j, x (j+1) = 2*(x j)^2-1) :
    ((range n).filter fun j => x j ≤ 0).card * ((7:ℝ)/5) ≤
    (∑ j ∈ range n, (1 - x j)) + (f (x n) - f (x 0)) := by
  have h := sum_le_sum (s := range n) fun j _ => step (x j) (hx j)
  simp_rw [← hr] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  have hf := sum_range_sub (fun j => f (x j)) n
  rw [← hf, ← sum_add_distrib]
  refine h.trans (sum_le_sum fun j _ => ?_)
  linarith

theorem entropy : (56:ℕ)^224 < 2^29 * 55^220 := by norm_num

theorem triangle (a : ℕ → ℂ) (b : ℕ → ℝ) (N : ℕ) {B : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hd : Antitone b)
    (h : ∀ i ≤ N, ‖∑ j ∈ range i, a j‖ ≤ B) :
    ‖∑ j ∈ range N, (b j : ℂ) * a j‖ ≤ b 0 * B := by
  let s (i : ℕ) := ∑ j ∈ range i, a j
  have aux (n : ℕ) (hn : n ≤ N) :
      ‖(∑ j ∈ range n, (b j : ℂ) * a j) - (b n : ℂ)*s n‖ ≤ (b 0 - b n)*B := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have hs : s (n+1) = s n + a n := sum_range_succ a n
      have he (u : ℂ) :
          u + b n * a n - b (n+1) * (s n + a n) =
          (u - b n * s n) + ((b n - b (n+1) : ℝ) : ℂ) * (s n + a n) := by
        push_cast
        ring
      rw [sum_range_succ, hs, he]
      apply (norm_add_le _ _).trans
      rw [← hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hd (Nat.le_succ n)))]
      have hn1 : ‖s (n+1)‖ ≤ B := h (n+1) hn
      linarith [ih (by omega), mul_le_mul_of_nonneg_left hn1
        (sub_nonneg.mpr (hd (Nat.le_succ n)))]
  have hi := norm_sub_norm_le (∑ j ∈ range N, (b j : ℂ)*a j) ((b N : ℂ)*s N)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb N)] at hi
  have hf : ‖s N‖ ≤ B := h N le_rfl
  linarith [aux N le_rfl, mul_le_mul_of_nonneg_left hf (hb N)]

end BOC.WindowEnergy

#print axioms BOC.WindowEnergy.step
#print axioms BOC.WindowEnergy.changes
#print axioms BOC.WindowEnergy.entropy
#print axioms BOC.WindowEnergy.triangle
