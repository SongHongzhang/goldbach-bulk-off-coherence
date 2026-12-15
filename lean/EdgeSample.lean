import Mathlib

namespace BOC.EdgeSample
open Finset
variable {ι : Type*}

def block (s : Finset ι) (c z : ι → ℂ) (j d : ℕ) :=
  ∑ i ∈ s, c i * (z i)^j * (1-z i)^d

theorem step (s : Finset ι) (c z : ι → ℂ) (j d : ℕ) :
    block s c z j d = block s c z (j+1) d + block s c z j (d+1) := by
  unfold block
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ, pow_succ]
  ring

theorem sampled (s : Finset ι) (c z : ι → ℂ) (j d : ℕ) (e : ℝ)
    (h : ∀ b ≤ d, ‖block s c z (j+b) 0‖ ≤ e) :
    ‖block s c z j d‖ ≤ 2^d * e := by
  induction d generalizing j with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    have h1 := ih j (fun b hb => h b (by omega))
    have h2 := ih (j+1) (fun b hb => by
      rw [show j+1+b = j+(b+1) by omega]
      exact h (b+1) (by omega))
    rw [show block s c z j (d+1) = block s c z j d - block s c z (j+1) d by
      linear_combination -(step s c z j d)]
    refine (norm_sub_le _ _).trans ?_
    rw [pow_succ]
    linarith

theorem small (s : Finset ι) (c z : ι → ℂ) (j d : ℕ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hr : ∀ i ∈ s, ‖1-z i‖ ≤ 1/64) :
    ‖block s c z j d‖ ≤ (1/64:ℝ)^d * ∑ i ∈ s, ‖c i‖ := by
  unfold block
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_comm ((1/64:ℝ)^d)]
  have h := pow_le_one₀ (norm_nonneg _) (hz i hi) (n := j)
  calc
    _ ≤ ‖c i‖ * 1 * (1/64:ℝ)^d := by gcongr; exact hr i hi
    _ = _ := by ring

theorem predict (s : Finset ι) (c z : ι → ℂ) (m : ℕ) (e : ℝ)
    (he : 0 ≤ e) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hr : ∀ i ∈ s, ‖1-z i‖ ≤ 1/64)
    (h : ∀ j, m ≤ j → j ≤ 2*m → ‖block s c z j 0‖ ≤ e) :
    ‖∑ i ∈ s, c i‖ ≤ 8^m * e + (1/16:ℝ)^m * ∑ i ∈ s, ‖c i‖ := by
  let b := (2:ℝ)^m * e + (1/64:ℝ)^m * ∑ i ∈ s, ‖c i‖
  have aux (r j d : ℕ) (ht : r+j+d = 2*m) :
      ‖block s c z j d‖ ≤ (2:ℝ)^r * b := by
    induction r generalizing j d with
    | zero =>
      rw [pow_zero, one_mul]
      by_cases hj : m ≤ j
      · refine (sampled s c z j d e (fun a ha => h _ (by omega) (by omega))).trans ?_
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (by omega : d ≤ m)) he
      · refine (small s c z j d hz hr).trans ?_
        apply le_add_of_nonneg_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) (by omega : m ≤ d)) (by positivity)
    | succ r ih =>
      have h1 := ih (j+1) d (by omega)
      have h2 := ih j (d+1) (by omega)
      rw [step, pow_succ]
      refine (norm_add_le _ _).trans ?_
      linarith
  have h0 := aux (2*m) 0 0 (by omega)
  simp only [block, pow_zero, mul_one] at h0
  refine h0.trans (le_of_eq ?_)
  dsimp [b]
  rw [mul_add, pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  norm_num

end BOC.EdgeSample
#print axioms BOC.EdgeSample.step
#print axioms BOC.EdgeSample.sampled
#print axioms BOC.EdgeSample.small
#print axioms BOC.EdgeSample.predict
