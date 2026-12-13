import Reduction

noncomputable section
namespace BOC

open MeasureTheory
open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def wave (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (a k : ℂ) * phase (k*t)
def primeLog (k : ℕ) : ℝ := if Nat.Prime k then Real.log k else 0
def high (n k : ℕ) : ℝ := primeLog k - if k^3 ≤ n then primeLog k else 0
def tone (n m : ℕ) (t : ℝ) : ℂ :=
  wave n (high n) t * wave n (high n) t * phase (-(m:ℝ)*t)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_orth (a b : ℕ) :
    (∫ t in (0:ℝ)..1, phase (((a:ℝ)-b)*t)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [h, phase, intervalIntegral.integral_const]
  simp only [h, ↓reduceIte]
  let z : ℤ := (a:ℤ) - b
  have hz : z ≠ 0 := by unfold z; omega
  have hc : (z:ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hz)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have he : ∀ t : ℝ, phase (((a:ℝ)-b)*t) =
      Complex.exp ((z:ℂ) * (2 * Real.pi * Complex.I) * t) := by
    intro t
    unfold phase z
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [Complex.exp_int_mul_two_pi_mul_I]

theorem high_eq (n k : ℕ) :
    high n k = if Nat.Prime k ∧ n < k^3 then Real.log k else 0 := by
  unfold high primeLog
  split_ifs <;> simp_all
  omega

theorem continuous_wave (n : ℕ) (a : ℕ → ℝ) : Continuous (wave n a) := by
  unfold wave phase
  fun_prop

theorem continuous_tone (n m : ℕ) : Continuous (tone n m) := by
  exact ((continuous_wave n (high n)).mul (continuous_wave n (high n))).mul
    (by unfold phase; fun_prop)

theorem wave_conv (n m : ℕ) (a b : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, wave n a t * wave n b t * phase (-(m:ℝ)*t)) =
    ((∑ k ∈ Finset.range (n+1),
      if k ≤ m ∧ m-k ≤ n then a k * b (m-k) else 0 : ℝ) : ℂ) := by
  let u (k l : ℕ) (t : ℝ) := ((a k:ℂ) * b l) * phase ((((k+l:ℕ):ℝ)-m)*t)
  have hu (k l : ℕ) : Continuous (u k l) := by unfold u phase; fun_prop
  have e (t : ℝ) : wave n a t * wave n b t * phase (-(m:ℝ)*t) =
      ∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1), u k l t := by
    unfold wave
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold u
    rw [show (((k+l:ℕ):ℝ)-m)*t = k*t + l*t + -(m:ℝ)*t by push_cast; ring,
        phase_add, phase_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum _ (fun l _ => hu k l)).intervalIntegrable _ _), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ => (hu k l).intervalIntegrable _ _)]
  simp only [u, intervalIntegral.integral_const_mul, phase_orth, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ m
  · have he (l : ℕ) : k+l = m ↔ l = m-k := by omega
    simp only [he, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, hk, true_and]
    split <;> simp
  · have he (l : ℕ) : k+l ≠ m := by omega
    simp [he, hk]

theorem full_tone (n m : ℕ) :
    (∫ t in (0:ℝ)..1, tone n m t) = (weighted n m : ℂ) := by
  unfold tone
  rw [wave_conv]
  unfold weighted eligible
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [high_eq, high_eq]
  split_ifs <;> simp_all

end BOC
#print axioms BOC.phase_orth
#print axioms BOC.wave_conv
#print axioms BOC.full_tone
