import Circle

noncomputable section
namespace BOC
open MeasureTheory

def kernel (n : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (length n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)) / (length n:ℝ)

def coeff (s : Set ℝ) (n m : ℕ) : ℝ :=
  (∫ t in (0:ℝ)..1, s.indicator (tone n m) t).re

theorem shift_le (n j : ℕ) (hn : 2 ≤ n) (hj : j < length n) : 2^(j+1) ≤ n := by
  unfold length at hj
  by_cases h : j = 0
  · simpa [h] using hn
  exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    (show j+1 ≤ Nat.log 2 n by omega)).trans (Nat.pow_log_le_self 2 (by omega))

theorem cos_tone (n d : ℕ) (hd : d ≤ n) (t : ℝ) :
    (Real.cos (2*Real.pi*d*t) : ℂ) * tone n n t =
    (tone n (n-d) t + tone n (n+d) t) / 2 := by
  have h : (Real.cos (2*Real.pi*d*t) : ℂ) = (phase (d*t) + phase (-(d:ℝ)*t)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    unfold phase
    rw [show 2*Real.pi*((d:ℝ)*t) = 2*Real.pi*d*t by ring,
        show 2*Real.pi*(-(d:ℝ)*t) = -(2*Real.pi*d*t) by ring, Complex.ofReal_neg]
  unfold tone
  rw [h, Nat.cast_sub hd, Nat.cast_add,
    show -((n:ℝ)-d)*t = d*t + -(n:ℝ)*t by ring,
    show -((n:ℝ)+d)*t = -(d:ℝ)*t + -(n:ℝ)*t by ring, phase_add, phase_add]
  ring

theorem on_arc {s : Set ℝ} (hs : MeasurableSet s) {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    IntervalIntegrable (s.indicator f) volume 0 1 := by
  have hi := hf.intervalIntegrable (μ := volume) 0 1
  exact ⟨hi.1.indicator hs, hi.2.indicator hs⟩

theorem kernel_coeff (n : ℕ) (hn : 2 ≤ n) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ t in (0:ℝ)..1, s.indicator (fun u => (kernel n u:ℂ) * tone n n u) t).re =
    avg n (coeff s n) := by
  let f (j : ℕ) (t : ℝ) := s.indicator (tone n (n-2^(j+1))) t +
    s.indicator (tone n (n+2^(j+1))) t
  let c : ℝ := 1 / (2 * (length n:ℝ))
  have he (t : ℝ) : s.indicator (fun u => (kernel n u:ℂ) * tone n n u) t =
      (c:ℂ) * ∑ j ∈ Finset.range (length n), f j t := by
    by_cases ht : t ∈ s
    · simp only [f, Set.indicator_of_mem ht, kernel, Complex.ofReal_div, Complex.ofReal_sum]
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      have hj (j : ℕ) (h : j ∈ Finset.range (length n)) :
          (Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t):ℂ) * tone n n t =
          (tone n (n-2^(j+1)) t + tone n (n+2^(j+1)) t) / 2 := by
        simpa using cos_tone n _ (shift_le n j hn (Finset.mem_range.mp h)) t
      rw [Finset.sum_congr rfl hj, ← Finset.sum_div]
      unfold c
      push_cast
      ring
    · simp [f, ht]
  have hi (m : ℕ) := on_arc hs (continuous_tone n m)
  have hf (j : ℕ) : IntervalIntegrable (f j) volume 0 1 := (hi _).add (hi _)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => hf j),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  unfold f
  simp_rw [intervalIntegral.integral_add (hi _) (hi _), Complex.add_re]
  unfold avg coeff c
  ring

theorem coeff_compl (n m : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    coeff sᶜ n m = weighted n m - coeff s n m := by
  have h : (∫ t in (0:ℝ)..1, sᶜ.indicator (tone n m) t) +
      (∫ t in (0:ℝ)..1, s.indicator (tone n m) t) = (weighted n m : ℂ) := by
    rw [← intervalIntegral.integral_add (on_arc hs.compl (continuous_tone n m))
      (on_arc hs (continuous_tone n m)), ← full_tone]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t ∈ s <;> simp [ht]
  exact eq_sub_of_add_eq (congrArg Complex.re h)

theorem split_coeff (n : ℕ) (hn : 2 ≤ n) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ t in (0:ℝ)..1, sᶜ.indicator
      (fun u => ((1 - kernel n u : ℝ):ℂ) * tone n n u) t).re =
    weighted n n - avg n (weighted n) - (coeff s n n - avg n (coeff s n)) := by
  have he (t : ℝ) : sᶜ.indicator (fun u => ((1 - kernel n u : ℝ):ℂ) * tone n n u) t =
      sᶜ.indicator (tone n n) t - sᶜ.indicator (fun u => (kernel n u:ℂ) * tone n n u) t := by
    by_cases ht : t ∈ s <;> simp [ht, sub_mul]
  have hk : Continuous (kernel n) := by unfold kernel; fun_prop
  have hc : Continuous (fun u => (kernel n u:ℂ) * tone n n u) :=
    (Complex.continuous_ofReal.comp hk).mul (continuous_tone n n)
  simp_rw [he]
  rw [intervalIntegral.integral_sub (on_arc hs.compl (continuous_tone n n))
      (on_arc hs.compl hc), Complex.sub_re, kernel_coeff n hn hs.compl]
  change coeff sᶜ n n - _ = _
  rw [show coeff sᶜ n = fun m => weighted n m - coeff s n m from
    funext (fun m => coeff_compl n m hs), avg_sub]
  ring

end BOC
#print axioms BOC.shift_le
#print axioms BOC.cos_tone
#print axioms BOC.kernel_coeff
#print axioms BOC.coeff_compl
#print axioms BOC.split_coeff
