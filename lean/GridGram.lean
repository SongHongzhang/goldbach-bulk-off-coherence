import Mathlib

namespace BOC.GridGram
open Finset

theorem split (x y : ℂ) :
    (x * star y).re + (x*y).re = 2*x.re*y.re ∧
    (x * star y).re - (x*y).re = 2*x.im*y.im := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor <;> ring

theorem paired {R : Type*} [CommRing R] {x y z w : R} (hs : x+y=z+w)
    (hp : (x+y)*z*w=(z+w)*x*y) : (x+y)*(x-z)*(z-y)=0 := by
  rw [← hs] at hp
  linear_combination hp + (x+y)*z*hs

theorem toeplitz (r t : ℝ) (hr : 0 ≤ r) (ht : -1 ≤ t) :
    1+r^2-2*r*t ≤ (1+r)^2 := by
  nlinarith [mul_le_mul_of_nonneg_left ht hr]

theorem sphere {a b c d L : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c)
    (h : |a-c| ≤ L) (hd : d=Real.sqrt a-Real.sqrt c) :
    |d| ≤ L/(2*Real.sqrt b) := by
  have hh := Real.sqrt_le_sqrt ha
  have hi := Real.sqrt_le_sqrt hc
  have hf : |d| * (Real.sqrt a+Real.sqrt c)=|a-c| := by
    rw [hd, ← abs_of_nonneg (show 0 ≤ Real.sqrt a+Real.sqrt c by positivity),
      ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (show 0 ≤ a by linarith), Real.sq_sqrt (show 0 ≤ c by linarith)]
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt b)).mpr
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : 2*Real.sqrt b ≤
    Real.sqrt a+Real.sqrt c) (abs_nonneg _)) (hf.le.trans h)

theorem schur (a b c x : ℝ) (hb : b*x=c) :
    a-2*x*c+b*x^2=a-x*c := by
  linear_combination x*hb

theorem schurLower {a t h b : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hp : h*(1+b) ≤ a-t) : h ≤ a-t := by
  nlinarith [mul_nonneg hb hh]

variable {ι : Type*}

theorem cross (S : Finset ι) (u v w : ι → ℝ) (a : ℝ)
    (h : ∑ j ∈ S, u j*w j = 0) :
    (∑ j ∈ S, (v j+a*u j)*w j) = ∑ j ∈ S, v j*w j := by
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, h, add_zero, mul_zero]

theorem variance (S : Finset ι) (u v : ι → ℝ) (a : ℝ)
    (h : ∑ j ∈ S, u j*v j = 0) (hu : ∑ j ∈ S, (u j)^2 = (S.card : ℝ)) :
    (∑ j ∈ S, (v j+a*u j)^2) = (∑ j ∈ S, (v j)^2) + a^2*S.card := by
  have hx : ∀ j, (v j+a*u j)^2 = (v j)^2+(2*a)*(u j*v j)+a^2*(u j)^2 := by
    intro j
    ring
  simp only [hx, sum_add_distrib, ← mul_sum, hu, h, mul_zero, add_zero]

theorem conjugatePair (u v : ℂ) :
    (u * star v + star u * v) = ((2*(u * star v).re : ℝ) : ℂ) := by
  rw [Complex.ext_iff]
  simp [Complex.mul_re, Complex.mul_im]
  constructor <;> ring

end BOC.GridGram

#print axioms BOC.GridGram.split
#print axioms BOC.GridGram.paired
#print axioms BOC.GridGram.toeplitz
#print axioms BOC.GridGram.sphere
#print axioms BOC.GridGram.schur
#print axioms BOC.GridGram.schurLower
#print axioms BOC.GridGram.cross
#print axioms BOC.GridGram.variance
#print axioms BOC.GridGram.conjugatePair
