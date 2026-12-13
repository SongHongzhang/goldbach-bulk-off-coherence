import Mathlib

noncomputable section
namespace BOC.Parity

/-- Remove the common divisor from a possibly non-unit progression. -/
theorem progression {m q x : ℕ} (hm : 0 < m) :
    let c := m.gcd q
    (m / c).Coprime (q / c) ∧
      (x ≡ m [MOD q] ↔ ∃ t, x = c * t ∧ t ≡ m / c [MOD q / c]) := by
  intro c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hm
  have hm' : c ∣ m := Nat.gcd_dvd_left _ _
  have hq' : c ∣ q := Nat.gcd_dvd_right _ _
  refine ⟨Nat.coprime_div_gcd_div_gcd hc, ?_⟩
  constructor
  · intro h
    have hx : c ∣ x := (h.dvd_iff hq').mpr hm'
    refine ⟨x / c, (Nat.mul_div_cancel' hx).symm, ?_⟩
    apply Nat.ModEq.mul_left_cancel' hc.ne'
    rwa [Nat.mul_div_cancel' hx, Nat.mul_div_cancel' hm', Nat.mul_div_cancel' hq']
  · rintro ⟨t, rfl, ht⟩
    have e := ht.mul_left' c
    rwa [Nat.mul_div_cancel' hm', Nat.mul_div_cancel' hq'] at e

/-- Pull a divisor condition back under multiplication by c. -/
theorem pullback {d c : ℕ} (hd : 0 < d) (t : ℕ) :
    d ∣ c * t ↔ d / d.gcd c ∣ t := by
  have hg := Nat.gcd_pos_of_pos_left c hd
  have hx := Nat.mul_div_cancel' (Nat.gcd_dvd_left d c)
  have hy := Nat.mul_div_cancel' (Nat.gcd_dvd_right d c)
  constructor
  · intro h
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [hx, ← mul_assoc, hy]
  · intro h
    have e := Nat.mul_dvd_mul_left (d.gcd c) (dvd_mul_of_dvd_right h (c / d.gcd c))
    rwa [hx, ← mul_assoc, hy] at e

/-- Pointwise form of the difference of the two same-parity counts. -/
theorem diagonal (s t v w : ℝ) :
    ((1 + s) * v / 2) * ((1 + t) * w / 2) -
    ((1 - s) * v / 2) * ((1 - t) * w / 2) =
    (s * v * w + v * (t * w)) / 2 := by ring

/-- Differential identity for the two-prime layer. -/
theorem gap {s a : ℝ} {f : ℝ → ℝ} (h : HasDerivAt f a s)
    (hs : 0 < s) (ht : s < 1) :
    HasDerivAt (fun x => ((1 - 2 * x) / (x * (1 - x))) * f x ^ 2)
      (a ^ 2 - 2 * f s ^ 2 / (s * (1 - s)) -
        (a - (1 - 2 * s) / (s * (1 - s)) * f s) ^ 2) s := by
  have hu : s * (1 - s) ≠ 0 := (mul_pos hs (by linarith)).ne'
  have hi := hasDerivAt_id' s
  have hr := (((hi.const_mul 2).const_sub 1).div
    (hi.mul (hi.const_sub 1)) hu).mul (h.pow 2)
  convert hr using 1
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
  have ht' : 1 - s ≠ 0 := by linarith
  field_simp
  ring

/-- Pair each element with its reflected partner. -/
theorem reflect {ι : Type*} [Fintype ι] (r : Equiv.Perm ι) (w : ι → ℝ)
    (s : ℝ) (scale : ∀ d, w (r d) = s * w d)
    (t : ι → ℝ) (opposite : ∀ d, t (r d) = -t d) :
    ∑ d, w d * t d = (1 - s) * ∑ d, w d * max (t d) 0 := by
  have h : ∑ d, w d * max (-t d) 0 = s * ∑ d, w d * max (t d) 0 := by
    rw [← Equiv.sum_comp r (fun d => w d * max (-t d) 0), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [scale, opposite, neg_neg, mul_assoc]
  have e : ∑ d, w d * t d =
      (∑ d, w d * max (t d) 0) - ∑ d, w d * max (-t d) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← mul_sub]
    congr 1
    simp only [max_def]
    split_ifs <;> linarith
  rw [e, h]
  ring

end BOC.Parity

#print axioms BOC.Parity.progression
#print axioms BOC.Parity.pullback
#print axioms BOC.Parity.diagonal
#print axioms BOC.Parity.gap
#print axioms BOC.Parity.reflect
