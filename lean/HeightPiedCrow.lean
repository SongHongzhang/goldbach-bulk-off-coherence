import Mathlib

namespace BOC.HeightPiedCrow

theorem doubling (z : ℂ) (h : ℕ) :
    (1-z)*∏ i ∈ Finset.range h, (1+z^(2^i))=1-z^(2^h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]
    ring

theorem hit (h : ℕ) :
    ∏ _i ∈ Finset.range h, (1+(1:ℂ))=2^h := by norm_num

theorem meanStep {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b : ℝ)
    (h : 0 < b) (M : ℝ) (ha : |∑ i ∈ s, f i| ≤ M) :
    |(∑ i ∈ s, f i)/b| ≤ M/b := by
  rw [abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right ha h.le

theorem freePower (g q b : ℕ) (e : q=g*b) :
    q^2=g^2*b^2 := by simp [e, mul_pow]

theorem divide (a b c t : ℕ) (ha : t ∣ a) (hb : t ∣ b) :
    t ∣ a + b*c := dvd_add ha (dvd_mul_of_dvd_left hb c)

theorem telescope (h a b d : ℝ) (hh : 0 < h) :
    (h*d+(a-b))/h-d = (a-b)/h := by field_simp; ring

theorem pairError (a b M : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a-b| ≤ 2*M := (abs_sub a b).trans (by linarith)

theorem sign (f d e : ℝ) (h : |f-d| ≤ e) (hf : e ≤ f) : 0 ≤ d := by
  linarith [(abs_le.mp h).2]

#print axioms doubling
#print axioms hit
#print axioms meanStep
#print axioms freePower
#print axioms divide
#print axioms telescope
#print axioms pairError
#print axioms sign

end BOC.HeightPiedCrow
