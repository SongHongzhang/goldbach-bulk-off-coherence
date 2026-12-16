import Mathlib
namespace BOC.HeightSandpiper
open Finset

theorem splitBit (a b : ℤ) (ha : a*a=1) (hb : b*b=1) :
    1-a*b=(a-b)^2/2 := by
  have h : (a-b)^2=(1-a*b)*2 := by linear_combination ha+hb
  rw [h, Int.mul_ediv_cancel _ (by decide : (2:ℤ) ≠ 0)]

theorem positiveBest {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, z i ≤ 1) :
    ∑ i ∈ s, w i*z i ≤ ∑ i ∈ s, w i :=
  sum_le_sum fun i h => mul_le_of_le_one_right (hw i h) (hz i h)

theorem cut (w a b : ℝ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    w*a*b=w-2*w*(if a=b then 0 else 1) := by
  rcases ha with h|h <;> rcases hb with g|g <;> rw [h,g] <;> norm_num <;> ring

theorem residue (m x y : ℤ) (h : y ≡ -x [ZMOD m]) : m ∣ x+y := by
  have u := h.add_left x
  rw [add_neg_cancel] at u
  exact Int.modEq_zero_iff_dvd.mp u

theorem keep {x y p q : ℕ} (h : x=p*q*y) : p ∣ x ∧ q ∣ x := by
  rw [h]
  exact ⟨⟨q*y,by ring⟩,⟨p*y,by ring⟩⟩

theorem peak {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (b : ℝ) (h : s.card*b < ∑ i ∈ s, f i) : ∃ i ∈ s, b < f i := by
  by_contra! ht
  have g := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul] at g
  linarith

theorem scale (H R e : ℝ) (hr : R ≠ 0) (hh : H ≠ 0)
    (he : 0 ≤ e/H) :
    H*((R*Real.sqrt (e/H))/R)^2=e := by
  rw [mul_div_cancel_left₀ _ hr, Real.sq_sqrt he]
  field_simp

theorem margin (x y z a : ℝ) (h : 2*a ≤ x) (hy : |y-x| ≤ a/2) (hz : |z| ≤ a/2) :
    a ≤ y-z := by
  linarith [(abs_le.mp hy).1, (abs_le.mp hz).2]

#print axioms splitBit
#print axioms positiveBest
#print axioms cut
#print axioms residue
#print axioms keep
#print axioms peak
#print axioms scale
#print axioms margin
end BOC.HeightSandpiper
