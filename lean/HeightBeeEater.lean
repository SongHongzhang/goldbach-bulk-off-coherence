import Mathlib

namespace BOC.HeightBeeEater

def marked (i : ZMod 7) : Prop := i=0 ∨ i=1 ∨ i=3

instance (i : ZMod 7) : Decidable (marked i) := by
  unfold marked
  infer_instance

theorem cover : ∀ x y : ZMod 7, ∃ k : ZMod 7,
    marked (x+4*k) ∧ marked (y+4*k) := by decide

theorem average (a : ℝ) : 3*(-1)+4*(3/4+a/4)=a := by ring

theorem signs (a : ℝ) (ha : -1 ≤ a) (hb : a ≤ 1) :
    1/2 ≤ 3/4+a/4 ∧ 3/4+a/4 ≤ 1 := by constructor <;> linarith

theorem centered (a b c : ℝ) (ha : a=0) : b-c*a=b := by rw [ha]; ring

theorem deficit (d r k : ℕ) (hk : k ≤ d) (h : 2*(d-k) ≤ d) (hu : k ≤ 49*(2*r)) :
    d ≤ 196*r := by omega

theorem spectral (x : ℝ) (hx : 1/2 ≤ x) : x/18 ≤ x^2/(2*(4+x)) := by
  apply (le_div_iff₀ (by linarith : 0 < 2*(4+x))).mpr
  nlinarith

theorem logLarge (x g : ℝ) (hx : 1/2 ≤ x) (hg : x^2/(2*(4+x)) ≤ g) :
    Real.log (2*x) ≤ 36*g := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2*x), spectral x hx]

theorem sumPower (d r g : ℝ) (hr : d ≤ 196*r)
    (hg : r*Real.log 2 ≤ 36*g) : d*Real.log 2/7056 ≤ g := by
  linarith [mul_le_mul_of_nonneg_right hr (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

theorem detScale (d : ℕ) (h : 0 < d) : 4^d > (2:ℕ)^d :=
  Nat.pow_lt_pow_left (by decide) h.ne'

theorem readBack (h d r : ℝ) :
    2*h^2*(4*r-d)=h^2*(8*r-2*d) := by ring

#print axioms cover
#print axioms average
#print axioms signs
#print axioms centered
#print axioms deficit
#print axioms spectral
#print axioms logLarge
#print axioms sumPower
#print axioms detScale
#print axioms readBack

end BOC.HeightBeeEater
