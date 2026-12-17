import Mathlib

namespace BOC.HeightBernieria

theorem kernel (t : ℝ) : (1-t)^2=2*(1-t)-(1-t^2) := by ring

theorem telescope (t l : ℝ) (hl : 0 < l) :
    (1-t)^2/(2*l) = (1-t)/l-(1-t^2)/(2*l) := by field_simp; ring

theorem dyadic (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k-f (k+1)) = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem expKernel (l u : ℝ) :
    Real.exp (-(2*l)*u) = (Real.exp (-l*u))^2 := by
  rw [show -(2*l)*u=(-l*u)+(-l*u) by ring, Real.exp_add, sq]

theorem reciprocal (q e t : ℝ) (hq : 0 < q) (he : q/2 ≤ e)
    (he' : e ≤ q) (ht : q-e ≤ t) :
    0 ≤ q/e-1 ∧ q/e-1 ≤ 2*t/q := by
  have hp : 0 < e := by linarith
  have ht' : 0 ≤ t := by linarith
  constructor
  · rw [sub_nonneg, le_div_iff₀ hp]; linarith
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht hq.le,
      mul_le_mul_of_nonneg_right he ht']

theorem linearPart (d n b t : ℝ) :
    (d-6*n*(1-t)+(n+b)*(1-t)^2)-
    (d-6*n*(1-t)+n*(1-t)^2)=b*(1-t)^2 := by ring

theorem tail (H : ℝ) (h : 0 < H) :
    H^2/H^5 + 1/H^3=2/H^3 := by field_simp; ring

#print axioms kernel
#print axioms telescope
#print axioms dyadic
#print axioms expKernel
#print axioms reciprocal
#print axioms linearPart
#print axioms tail

end BOC.HeightBernieria
