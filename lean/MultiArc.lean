import Mathlib

namespace BOC.MultiArc
open Finset

theorem loss {a b c d : ℝ} (h₁ : (2/5)*a ≤ b)
    (h₂ : c ≤ a/10) (h₃ : d ≤ a/10) : a/5 ≤ b-c-d := by
  linarith

theorem corr {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (a : ι → Prop)
    [DecidablePred a] {m g b : ℝ}
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hu : ∑ i ∈ s, u i ^ 2 ≤ g) (hv : ∑ i ∈ s, v i ^ 2 ≤ g)
    (ha : ∑ i ∈ s.filter a, u i ^ 2 ≤ m*g)
    (hc : ∑ i ∈ s.filter (fun i => ¬ a i), v i ^ 2 ≤ m*g)
    (he : m ≤ b^2) :
    ∑ i ∈ s, |u i| * |v i| ≤ 2*b*g := by
  have step (t : Finset ι) (ht : t ⊆ s) (x y : ι → ℝ)
      (hx : ∑ i ∈ t, x i ^ 2 ≤ m*g)
      (hy : ∑ i ∈ s, y i ^ 2 ≤ g) :
      ∑ i ∈ t, |x i| * |y i| ≤ b*g := by
    have h := sum_mul_sq_le_sq_mul_sq t (fun i => |x i|) (fun i => |y i|)
    simp only [sq_abs] at h
    have ht' : ∑ i ∈ t, y i ^ 2 ≤ g :=
      (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg _)).trans hy
    have hp := (h.trans (mul_le_mul hx ht' (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hm hg))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he hg) hg)
    exact le_of_sq_le_sq (by convert hp using 1; ring) (mul_nonneg hb hg)
  have h₁ := step _ (filter_subset a s) u v ha hv
  have h₂ := step _ (filter_subset (fun i => ¬ a i) s) v u hc hu
  simp_rw [mul_comm |v _|] at h₂
  have h := add_le_add h₁ h₂
  rw [sum_filter_add_sum_filter_not] at h
  linarith

theorem cost {t k : ℕ} (hl : k ≤ t+1) :
    k^(t+1-k) * (k^3)^k ≤ (t+1)^(3*(t+1)) := by
  rw [← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem tail {x a b : ℝ} (m : ℕ) (hb : 0 ≤ b)
    (h : a ≤ 2^m*b) (hs : x^m*b ≤ 1) (hk : 4 ≤ x) :
    a ≤ (1/2:ℝ)^m := by
  have h₁ : (4:ℝ)^m * b ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hk m) hb).trans hs
  calc
    a ≤ 2^m*b := h
    _ = (1/2:ℝ)^m * (4^m*b) := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁

end BOC.MultiArc
#print axioms BOC.MultiArc.loss
#print axioms BOC.MultiArc.corr
#print axioms BOC.MultiArc.cost
#print axioms BOC.MultiArc.tail
