import Mathlib

namespace BOC.EvenWindow

open Finset

theorem paired {ι : Type*} (s : Finset ι) (a b : ι → ℤ) (f : ι → ι)
    (hs : ∀ i ∈ s, f i ∈ s) (hf : ∀ i ∈ s, f (f i) = i)
    (hb : ∀ i ∈ s, b i + b (f i) = a i) (hz : ∑ i ∈ s, a i = 0) :
    ∑ i ∈ s, b i = 0 := by
  have e : ∑ i ∈ s, b i = ∑ i ∈ s, b (f i) := by
    exact sum_bij' (fun i _ => f i) (fun i _ => f i) hs hs hf hf
      (fun i hi => by rw [hf i hi])
  have q : ∑ i ∈ s, (b i + b (f i)) = ∑ i ∈ s, a i := sum_congr rfl hb
  rw [sum_add_distrib] at q
  omega

theorem window {ι : Type*} (s : Finset ι) (a : ι → ℤ) (d : ι → ℝ)
    (T D : ℝ) (ht : T ≤ D)
    (hz : ∑ i ∈ s, (if d i ≤ D then a i else 0) = 0) :
    ∑ i ∈ s, (if d i ≤ T then a i else 0) =
      -∑ i ∈ s, (if T < d i ∧ d i ≤ D then a i else 0) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← sum_add_distrib, ← hz]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all <;> linarith

theorem tilt (k K : ℕ) (h : k ≤ K) :
    (1 : ℝ) ≤ 6^K * (1 / 6 : ℝ)^k := by
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)

theorem mass {ι : Type*} (s : Finset ι) (a : ι → ℝ) (k : ι → ℕ)
    (K : ℕ) (hk : ∀ i ∈ s, k i ≤ K) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ 6^K * ∑ i ∈ s, ((1 / 6 : ℝ)^k i * a i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (ha i hi) (tilt _ _ (hk i hi))

theorem chooseBand (x r p D T : ℝ) (hr : 0 < r) (he : x = r*p)
    (hu : x ≤ D) (hl : T < x) :
    T/r < p ∧ p ≤ D/r := by
  rw [div_lt_iff₀ hr, le_div_iff₀ hr]
  constructor <;> nlinarith

theorem logSix : Real.log 6 < 1.9 := by
  have h := Real.log_lt_log (show (0:ℝ) < 6 by norm_num)
    (show (6:ℝ) < (1.1:ℝ)^19 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.1 by norm_num)]

theorem slack : (1 + Real.log 6) / 3 + 1 / 60 < 1 := by
  linarith [logSix]

end BOC.EvenWindow
#print axioms BOC.EvenWindow.paired
#print axioms BOC.EvenWindow.window
#print axioms BOC.EvenWindow.tilt
#print axioms BOC.EvenWindow.mass
#print axioms BOC.EvenWindow.chooseBand
#print axioms BOC.EvenWindow.logSix
#print axioms BOC.EvenWindow.slack
