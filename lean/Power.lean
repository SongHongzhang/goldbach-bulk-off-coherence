import Circle

noncomputable section
namespace BOC
open scoped ComplexConjugate

theorem phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, Complex.ofReal_neg]

theorem wave_power (n : ℕ) (a : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, ‖wave n a t‖ ^ 2) = ∑ k ∈ Finset.range (n+1), (a k)^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  let u (k l : ℕ) (t : ℝ) := ((a k:ℂ) * a l) * phase (((k:ℝ)-l)*t)
  have hu (k l : ℕ) : Continuous (u k l) := by unfold u phase; fun_prop
  have e (t : ℝ) : ((‖wave n a t‖ ^ 2 : ℝ):ℂ) =
      ∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1), u k l t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold wave
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold u
    rw [map_mul, Complex.conj_ofReal, phase_conj, sub_mul, sub_eq_add_neg, phase_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum _ (fun l _ => hu k l)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ => (hu k l).intervalIntegrable _ _)]
  simp only [u, intervalIntegral.integral_const_mul, phase_orth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hk, ↓reduceIte, Complex.ofReal_mul, sq]

theorem power_le (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0:ℝ)..1, ‖wave n (high n) t‖ ^ 2) ≤
      Real.log n * (Real.log 4 * n) := by
  have hln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [wave_power]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)) hln)
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero,
      Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [high_eq]
  by_cases hp : k.Prime
  · have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hl := log_nonneg_of_prime k hp
    have hu := Real.log_le_log (show (0:ℝ) < k by exact_mod_cast hp.pos)
      (show (k:ℝ) ≤ n by exact_mod_cast hk')
    simp only [hp, true_and, ↓reduceIte]
    split
    · rw [sq]
      exact mul_le_mul_of_nonneg_right hu hl
    · simpa using mul_nonneg hln hl
  · simp [hp]

end BOC
#print axioms BOC.phase_conj
#print axioms BOC.wave_power
#print axioms BOC.power_le
