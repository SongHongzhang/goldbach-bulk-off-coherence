import Mathlib

namespace BOC.PhaseGrid
open Finset

theorem quartet (z : ℂ) :
    z + z*Complex.I + z*Complex.I^2 + z*Complex.I^3 = 0 := by
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
    Complex.I_sq]
  ring

theorem response (z u : ℂ) (hz : z*star z = 1) :
    -Complex.I*z*(2*(Complex.I*star z*u).re : ℝ) =
      u-z^2*star u := by
  have hh (a : ℂ) : ((2*a.re : ℝ) : ℂ) = a+star a := by
    rw [Complex.ext_iff]
    simp
    ring
  rw [hh, star_mul, star_mul, star_star, show star Complex.I = -Complex.I by simp]
  linear_combination (-Complex.I^2*u)*hz +
    (-u+z^2*star u)*(Complex.I_sq)

theorem average (z u : ℂ) :
    (u-z^2*star u)+(u-(z*Complex.I)^2*star u)+
    (u-(-z)^2*star u)+(u-(-z*Complex.I)^2*star u) = 4*u := by
  simp only [mul_pow, Complex.I_sq]
  ring

theorem squareShift {a b d : ℝ} (hb : 0 < b) (ha : b ≤ a) (hd : 0 ≤ d) :
    Real.sqrt (a+d)-Real.sqrt a ≤ d/(2*Real.sqrt b) := by
  have h := Real.sqrt_le_sqrt ha
  have h' := Real.sqrt_le_sqrt (show a ≤ a+d by linarith)
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt b)).mpr
  nlinarith [Real.sq_sqrt (show 0 ≤ a by linarith),
    Real.sq_sqrt (show 0 ≤ a+d by linarith),
    mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ Real.sqrt (a+d)+Real.sqrt a-2*Real.sqrt b by linarith)]

theorem fitted {s u e : ℝ} (h : s-e = u) : u+e=s := by linarith

theorem stability {x y r s : ℝ} (h : x ≤ y+r) (h' : r ≤ x/2) (hs : y ≤ s) :
    x ≤ 2*s := by linarith

theorem transfer {ι : Type*} (S : Finset ι) (p r x y : ι → ℝ)
    (h : ∀ j ∈ S, y j = x j + r j) (d : ℝ) (hd : ∑ j ∈ S, p j*r j = d) :
    (∑ j ∈ S, p j*y j) - (∑ j ∈ S, p j*x j) = d := by
  rw [← hd, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [h j hj]
  ring

theorem obstruction {x c e : ℝ} (hc : 1/8 ≤ c) (he : |e| ≤ 1/16) (h : x = -c+e) :
    x < -1/1152 := by
  linarith [(abs_le.mp he).2]

end BOC.PhaseGrid

#print axioms BOC.PhaseGrid.quartet
#print axioms BOC.PhaseGrid.response
#print axioms BOC.PhaseGrid.average
#print axioms BOC.PhaseGrid.squareShift
#print axioms BOC.PhaseGrid.fitted
#print axioms BOC.PhaseGrid.stability
#print axioms BOC.PhaseGrid.transfer
#print axioms BOC.PhaseGrid.obstruction
