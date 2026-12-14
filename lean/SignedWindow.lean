import Mathlib

noncomputable section
namespace BOC.SignedWindow
open Finset

theorem expand {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) :
    (∏ i ∈ s, (a i - b i)) =
    ∑ t ∈ s.powerset, (∏ i ∈ t, -b i) * ∏ i ∈ s \ t, a i := by
  classical
  simp_rw [sub_eq_add_neg, add_comm (a _)]
  exact prod_add _ _ _

theorem oneAtom {p : ℝ} (hp : 2 ≤ p) :
    (p-2)/(p-1)*(1/(p-1)) + 1/(p-1)*(-1) = -1/(p-1)^2 ∧
    (p-2)/(p-1)*(1/(p-1))^2 + 1/(p-1)*(-1)^2 =
      1/(p-1)+(p-2)/(p-1)^3 := by
  have h : 0 < p-1 := by linarith
  constructor <;> field_simp <;> ring

theorem tail {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ≤ 1) (hs : s.card ≤ 2) :
    max ((∑ i ∈ s, f i)-2) 0 = 0 := by
  have h := sum_le_sum hf
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  have hh : (s.card : ℝ) ≤ 2 := by exact_mod_cast hs
  exact max_eq_right (by linarith)

theorem triple {a b c : ℝ} (ha : a ≤ 11/10) (hb : b ≤ 11/10)
    (hc : c ≤ 11/10) :
    7/10 ≤ max ((2-a)+(2-b)+(2-c)-2) 0 :=
  le_max_of_le_left (by linarith)

theorem clip (x y : ℝ) :
    |max (-x) 0 - max (-y) 0| ≤ |x-y| := by
  rw [abs_le]
  have h := neg_le_abs (x-y)
  have k := le_abs_self (x-y)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]

theorem debit (r t v : ℝ) :
    (r - max v 0) - (r-t) = t-v-max (-v) 0 := by
  rcases le_total v 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

end BOC.SignedWindow
#print axioms BOC.SignedWindow.expand
#print axioms BOC.SignedWindow.oneAtom
#print axioms BOC.SignedWindow.tail
#print axioms BOC.SignedWindow.triple
#print axioms BOC.SignedWindow.clip
#print axioms BOC.SignedWindow.debit
