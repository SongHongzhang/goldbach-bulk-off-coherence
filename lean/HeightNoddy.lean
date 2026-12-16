import Mathlib
namespace BOC.HeightNoddy
open Finset

theorem roots {z : ℂ} {m : ℕ} (hz : IsPrimitiveRoot z m) (d : ℕ) :
    ∑ j ∈ range m, (z^j)^d = if m ∣ d then (m:ℂ) else 0 := by
  simp_rw [← pow_mul, Nat.mul_comm _ d, pow_mul]
  split_ifs with h
  · simp [(hz.pow_eq_one_iff_dvd d).mpr h]
  · have e : z^d ≠ 1 := mt (hz.pow_eq_one_iff_dvd d).mp h
    have v := geom_sum_mul (z^d) m
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self] at v
    exact (mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr e)

theorem free {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    ‖∏ i ∈ s, z i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) hz

theorem loss {ι : Type*} (s : Finset ι) (z : ι → ℂ) (e : ι → ℝ)
    (h : ∀ i ∈ s, ‖z i‖ ≤ e i) : ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, e i :=
  (norm_sum_le _ _).trans (sum_le_sum h)

theorem geomTail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (m : ℕ) :
    ∑ i ∈ range m, x^i ≤ 2 := by
  have h := geom_sum_mul x m
  have v : 0 ≤ ∑ i ∈ range m, x^i := by positivity
  nlinarith [pow_nonneg hx m]

theorem ratio {x : ℝ} (hx : 0 ≤ x) (j : ℕ) (h : 2*x ≤ j+1) :
    x^(j+1)/(Nat.factorial (j+1):ℝ) ≤ (x^j/(Nat.factorial j:ℝ))/2 := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have a : 0 < (j.factorial:ℝ) := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hx j)]

theorem cover (k H : ℝ) (h : H ≤ k) : H-4*k ≤ -3*H := by linarith

theorem comparison (u v C D a s e : ℝ) (h : s*a ≤ u-v)
    (g : |u-C| ≤ e) (w : |v-D| ≤ e) : s*a-2*e ≤ C-D := by
  linarith [(abs_le.mp g).2, (abs_le.mp w).1]

#print axioms roots
#print axioms free
#print axioms loss
#print axioms geomTail
#print axioms ratio
#print axioms cover
#print axioms comparison
end BOC.HeightNoddy
