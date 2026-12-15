import Mathlib

namespace BOC.CoverSlope
open Finset

theorem translate (n x δ : ℤ) :
    (x+δ)+(n+δ-x+δ)=n+3*δ ∧ n+δ-x=n+2*δ-(x+δ) := by omega

theorem separate {n δ ε b : ℤ} (hn : 3*b < n) (hd : |δ| ≤ b) (he : |ε| ≤ b)
    (h : δ ≠ ε) : δ < n+2*δ ∧ ε < n+2*ε ∧ δ < n+2*ε ∧
    ε < n+2*δ ∧ n+2*δ ≠ n+2*ε := by
  rw [abs_le] at hd he
  omega

theorem packing {x y w : ℝ} (h : w^2 ≤ x*y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*w ≤ x+y := by
  nlinarith [sq_nonneg (x-y)]

theorem cap {x y f w : ℝ} (hw : 0 ≤ w) (h : x*y = w^2)
    (hx : f ≤ x) (hy : f ≤ y) : f ≤ w := by
  by_contra! hf
  have hf' : 0 ≤ f := by linarith
  nlinarith [mul_le_mul hx hy hf' (le_trans hf' hx)]

theorem floorEq {x y l w : ℝ} (hp : 0 < l) (hx : l ≤ x) (hy : l ≤ y)
    (hw : 0 ≤ w) (h : w ≤ l) (he : x*y=w^2) :
    x=l ∧ y=l ∧ w=l := by
  have hx' : x ≤ l := by nlinarith [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ x)]
  have hy' : y ≤ l := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ y)]
  have a := le_antisymm hx' hx
  have b := le_antisymm hy' hy
  exact ⟨a,b,by rw [a,b] at he; nlinarith⟩

theorem deficit {a b x y z e : ℝ} (he : 0 ≤ e)
    (hx : x ≤ a+e) (hy : y ≤ b+e) (hz : 0 ≤ z) (hle : z ≤ e)
    (h : a+b-e ≤ x+y+z) : |x-y-5*z-(a-b)| ≤ 9*e := by
  rw [abs_le]
  constructor <;> linarith

theorem slope {C f₀ f₁ f₃ l g : ℝ} (h : C=f₀+f₁+f₃)
    (he : C*g=C*l/2-l*(f₁+3*f₃)) :
    2*C*g=l*(f₀-f₁-5*f₃) := by
  rw [h] at he ⊢
  linarith

theorem supporting {p q s x y v : ℝ}
    (ha : p = v+s*x) (hb : v+s*y ≤ q) : p+s*(y-x) ≤ q := by linarith

theorem sign {a b c u : ℝ} (hu : 0 < u)
    (h : a*b=c) (hc : u ≤ c) (ha : 0 < a) : 0 < b := by
  by_contra! hn
  nlinarith

end BOC.CoverSlope
#print axioms BOC.CoverSlope.translate
#print axioms BOC.CoverSlope.separate
#print axioms BOC.CoverSlope.packing
#print axioms BOC.CoverSlope.cap
#print axioms BOC.CoverSlope.floorEq
#print axioms BOC.CoverSlope.deficit
#print axioms BOC.CoverSlope.slope
#print axioms BOC.CoverSlope.supporting
#print axioms BOC.CoverSlope.sign
