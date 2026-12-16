import Mathlib

namespace BOC.HeightDawn

open Finset

theorem logError (x y ε : ℝ) (hx : 1/2 ≤ Real.exp x)
    (he : ε ≤ 1/4) (hd : |y-Real.exp x| ≤ ε) :
    0 < y ∧ |Real.log y-x| ≤ 4*ε := by
  have hy : 1/4 ≤ y := by linarith [(abs_le.mp hd).1]
  have hp : 0 < y := by linarith
  have hn := (abs_nonneg _).trans hd
  have g := Real.log_le_sub_one_of_pos (div_pos hp (Real.exp_pos x))
  have f := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos x) hp)
  rw [Real.log_div hp.ne' (Real.exp_pos x).ne', Real.log_exp] at g
  rw [Real.log_div (Real.exp_pos x).ne' hp.ne', Real.log_exp] at f
  have a : y / Real.exp x ≤ 1 + 4*ε := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    nlinarith [(abs_le.mp hd).2]
  have b : Real.exp x / y ≤ 1 + 4*ε := by
    rw [div_le_iff₀ hp]
    nlinarith [(abs_le.mp hd).1]
  exact ⟨hp,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem spectral {ι : Type*} [Fintype ι] (a b : ι → ℝ) (s t : ℝ)
    (ha : ∀ i, |a i| ≤ s) (hb : ∀ i, |b i| ≤ t) :
    |∑ i, a i*b i| ≤ Fintype.card ι*(s*t) := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using (sum_le_sum (s := univ) (fun i _ => show |a i*b i| ≤ s*t by
    rw [abs_mul]
    exact mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))))

theorem scaled (t u x v : ℝ) (ht : 0 < t)
    (hx : |x| ≤ u) (hv : |v| ≤ u) :
    |(x+v)/t| ≤ 2*u/t := by
  rw [abs_div, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  linarith [abs_add_le x v]

theorem unit {F : Type*} [CommRing F] (b x y : F) (hb : b=0) :
    (b*x+1)+b*y=1 := by simp [hb]

theorem minus {G : Type*} [Group G] (x : G) (n : ℕ) (h : x^(n+1)=x) :
    x^n=1 := by
  rw [pow_succ] at h
  exact mul_right_cancel (h.trans (one_mul x).symm)

theorem plus {G : Type*} [Group G] (x : G) (n : ℕ) (h : x^n=x⁻¹) :
    x^(n+1)=1 := by rw [pow_succ,h,inv_mul_cancel]

theorem precision (h t : ℝ) (hh : 0 < h) (ht : 0 < t) :
    h*t^4/(h*t^10)*t^5=1/t ∧ h*t^4/(h*t^10)=1/t^6 := by
  constructor <;> field_simp

#print axioms logError
#print axioms spectral
#print axioms scaled
#print axioms unit
#print axioms minus
#print axioms plus
#print axioms precision

end BOC.HeightDawn
