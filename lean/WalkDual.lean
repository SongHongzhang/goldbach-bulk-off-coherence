import Mathlib

namespace BOC.WalkDual
open Finset

theorem bound (S : Finset ℕ) (a g : ℕ → ℝ) {c e : ℝ}
    (h0 : g 0 - g 1 ≤ c) (h1 : g 1 - g 2 ≤ c)
    (ha : ∀ j ∈ S, 0 ≤ a j)
    (h : ∀ j ∈ S, g (j+2) - g (j+3) ≤ c)
    (he : g 2 - ∑ j ∈ S, a j * (g (j+2) - g (j+3)) ≤ e) :
    g 0 ≤ (2 + ∑ j ∈ S, a j)*c + e := by
  have hs : ∑ j ∈ S, a j * (g (j+2) - g (j+3)) ≤ (∑ j ∈ S, a j)*c := by
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (ha j hj)
  linarith

theorem remainder (S : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    x^2 - ∑ j ∈ S, a j * (x^(j+2) - x^(j+3)) =
      x^2 * (1 - (1-x) * ∑ j ∈ S, a j * x^j) := by
  rw [mul_sub, mul_one, ← mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_add]
  ring

theorem tail : (41:ℝ) * (1 - 39/40) * (39/40)^280 < 1/1152 := by
  rw [show 280 = 140 * 2 from rfl, pow_mul]
  norm_num

theorem endpoint {x : ℝ} (hx : 0 ≤ x) (hk : x ≤ 39/40) :
    (1-x) * x^280 ≤ (1-39/40 : ℝ) * (39/40)^280 := by
  have h : ∀ j : ℕ, 39 ≤ j →
      (1-x)*x^j ≤ (1-39/40 : ℝ)*(39/40)^j := by
    intro j hj
    let f : ℝ → ℝ := fun t => (1-t)*t^j
    have mono : MonotoneOn f (Set.Icc 0 (39/40)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · unfold f
        fun_prop
      · unfold f
        fun_prop
      · intro t ht
        rw [interior_Icc] at ht
        have hd := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul
          ((hasDerivAt_id' t).pow j)
        change 0 ≤ deriv (fun u : ℝ => (1-u)*u^j) t
        change HasDerivAt (fun u : ℝ => (1-u)*u^j)
          ((0-1)*t^j + (1-t)*((j:ℝ)*t^(j-1)*1)) t at hd
        rw [hd.deriv]
        have hj' : (39:ℝ) ≤ j := by exact_mod_cast hj
        have hu : (0:ℝ) ≤ t := ht.1.le
        have hv : t ≤ 39/40 := ht.2.le
        have hc : 0 ≤ (1-t)*(j:ℝ)-t := by nlinarith
        have he : t^j = t^(j-1)*t := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
        rw [he]
        nlinarith [mul_nonneg hc (pow_nonneg hu (j-1))]
    exact mono ⟨hx,hk⟩ ⟨by norm_num,le_rfl⟩ hk
  exact h 280 (by norm_num)

end BOC.WalkDual

#print axioms BOC.WalkDual.bound
#print axioms BOC.WalkDual.remainder
#print axioms BOC.WalkDual.tail
#print axioms BOC.WalkDual.endpoint
