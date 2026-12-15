import Mathlib

namespace BOC.PairMean

open Finset

theorem removeAxes (m d e p q s a b c r : ℝ) (hf : m = s*d*e+a)
    (hl : p = s*d+b) (hr : q = s*e+c) (i j : ℝ) :
    m-j*p-i*q+i*j*r - s*(d-i)*(e-j) - i*j*(r-s) = a-j*b-i*c := by
  rw [hf, hl, hr]
  ring

theorem productChange (x y u v : ℝ) :
    x*y-u*v = (x-u)*y+u*(y-v) := by ring

theorem signSelect {ι : Type*} (s : Finset ι) (r t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) :
    ∃ a : ι → ℝ, (∀ i, |a i| ≤ t i) ∧
      ∑ i ∈ s, a i * r i = ∑ i ∈ s, t i * |r i| := by
  refine ⟨fun i => if 0 ≤ r i then t i else -t i, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> simp [abs_of_nonneg (ht i)]
  · refine sum_congr rfl fun i _ => ?_
    dsimp only
    split
    · next hi => simp [abs_of_nonneg hi]
    · next hi => simp [abs_of_neg (lt_of_not_ge hi)]

theorem transfer {ι : Type*} (s : Finset ι) (a q m u : ι → ℝ)
    (t : ι → ℝ) (S R : ℝ) (hu : ∑ i ∈ s, a i * u i = 1)
    (ht : ∀ i, |a i| ≤ t i) :
    |(∑ i ∈ s, a i * q i) - R - S * ((∑ i ∈ s, a i * m i)-1)| ≤
      ∑ i ∈ s, t i * |q i - S*m i - (R-S)*u i| := by
  have he :
      (∑ i ∈ s, a i * q i) - R - S * ((∑ i ∈ s, a i * m i)-1) =
      ∑ i ∈ s, a i * (q i - S*m i - (R-S)*u i) := by
    calc
      _ = (∑ i ∈ s, a i * q i) - S * (∑ i ∈ s, a i * m i) -
          (R-S) * (∑ i ∈ s, a i * u i) := by rw [hu]; ring
      _ = _ := by
        simp only [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
  rw [he]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)

theorem corrected (v r s m e : ℝ) (h : v = r + (m-1)*s + e) :
    r-s = v-m*s-e := by linarith

theorem cost (c s m : ℝ) (hs : 0 ≤ s) (hm : (1+c)^2 ≤ m) :
    2*c*s ≤ (m-1)*s := by
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg c]) hs

end BOC.PairMean
#print axioms BOC.PairMean.removeAxes
#print axioms BOC.PairMean.productChange
#print axioms BOC.PairMean.signSelect
#print axioms BOC.PairMean.transfer
#print axioms BOC.PairMean.corrected
#print axioms BOC.PairMean.cost
