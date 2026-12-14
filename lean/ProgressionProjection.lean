import Mathlib

open Finset
noncomputable section
namespace BOC.ProgressionProjection

/-- A primitive frequency sees a progression only if the denominator divides
the step, up to the end of the last incomplete period. -/
theorem phase {z : ℂ} {q : ℕ} (hq : 0 < q) (hz : IsPrimitiveRoot z q)
    (a D N : ℕ) :
    ‖(∑ i ∈ range N, z^(a+D*i)) -
        (if q ∣ D then N*z^a else 0)‖ ≤ (N % q : ℕ) := by
  simp_rw [pow_add, pow_mul, ← mul_sum]
  by_cases hd : q ∣ D
  · rw [ite_eq_left hd, (hz.pow_eq_one_iff_dvd D).mpr hd]
    simp [mul_comm]
  rw [ite_eq_right hd, sub_zero, norm_mul, norm_pow, hz.norm'_eq_one hq.ne', one_pow, one_mul]
  have h₀ : z^D ≠ 1 := mt (hz.pow_eq_one_iff_dvd D).mp hd
  have h₁ : (z^D)^N = (z^D)^(N%q) := by
    have hp : (z^D)^q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    calc
      (z^D)^N = (z^D)^(N%q + q*(N/q)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hp, one_pow, mul_one]
  rw [geom_sum_eq h₀, h₁, ← geom_sum_eq h₀]
  apply (norm_sum_le _ _).trans
  simp [norm_pow, hz.norm'_eq_one hq.ne']

theorem project {ι : Type*} (s : Finset ι) (c z : ι → ℂ) (q : ι → ℕ)
    (hp : ∀ j ∈ s, 0 < q j) (hz : ∀ j ∈ s, IsPrimitiveRoot (z j) (q j))
    (a D N : ℕ) :
    ‖(∑ i ∈ range N, ∑ j ∈ s, c j * z j ^ (a+D*i)) -
        N*∑ j ∈ s with q j ∣ D, c j * z j ^ a‖ ≤
      ∑ j ∈ s, ‖c j‖ * (N % q j : ℕ) := by
  rw [sum_comm, sum_filter, mul_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  have e : (N:ℂ) * (if q j ∣ D then c j*z j^a else 0) =
      c j*(if q j ∣ D then N*z j^a else 0) := by split <;> ring
  rw [e, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (phase (hp j hj) (hz j hj) a D N) (norm_nonneg _)

/-- Projecting an induced coefficient forces both conductor divisibilities. -/
theorem prune {ι : Type*} (s : Finset ι) (f : ι → ℂ) (q : ι → ℕ)
    (D d e : ℕ) (h : ∀ i ∈ s, f i ≠ 0 → Nat.lcm d e ∣ q i)
    (hmiss : ¬d ∣ D ∨ ¬e ∣ D) :
    ∑ i ∈ s with q i ∣ D, f i = 0 := by
  apply sum_eq_zero
  intro i hi
  obtain ⟨his, hd⟩ := mem_filter.mp hi
  by_contra hne
  have h₀ := (h i his hne).trans hd
  rcases hmiss with hl|hr
  · exact hl ((Nat.dvd_lcm_left _ _).trans h₀)
  · exact hr ((Nat.dvd_lcm_right _ _).trans h₀)

/-- Off the arcs at step D, no root of unity of order dividing D is close. -/
theorem exterior {z : ℂ} (hz : ‖z‖ = 1) (a D N : ℕ)
    {u : ℝ} (hu : 0 < u) (hd : u ≤ ‖z^D-1‖) :
    ‖∑ i ∈ range N, z^(a+D*i)‖ ≤ 2/u := by
  have hn : z^D ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (hu.trans_le hd))
  simp_rw [pow_add, pow_mul, ← mul_sum]
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, geom_sum_eq hn, norm_div]
  refine div_le_div₀ (by norm_num) ?_ hu hd
  apply (norm_sub_le _ _).trans
  norm_num [norm_pow, hz]

end BOC.ProgressionProjection
#print axioms BOC.ProgressionProjection.phase
#print axioms BOC.ProgressionProjection.project
#print axioms BOC.ProgressionProjection.prune
#print axioms BOC.ProgressionProjection.exterior
