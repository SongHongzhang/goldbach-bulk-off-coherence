import Mathlib

namespace BOC.SharpShift

theorem hit {m z : ℝ} (hz : z^2 = m) (hm : 0 < m) (u v : ℝ) :
    u - z * (v/z) = u - v := by
  have h : z ≠ 0 := by intro e; rw [e] at hz; nlinarith
  field_simp

theorem marginal {m : ℝ} (hm : 0 < m) :
    (1/(m+1))*((m+1)/m)^2 + m/(m+1)*((m-1)*(m+1)/m^2)^2 =
      1+1/m^3 := by
  field_simp
  ring

theorem realPart {a t : ℝ} (ht : 0 < t) (y f : ℂ)
    (h : (t : ℂ)*Complex.I*y = (a : ℂ)-f) :
    y.re = -f.im/t := by
  have e := congrArg Complex.im h
  simp [Complex.mul_re, Complex.mul_im] at e
  apply (eq_div_iff ht.ne').2
  linarith

theorem scale {z t S : ℝ} (hz : 0 < z) (ht : 0 < t) (hS : 0 ≤ S) :
    (z/t)*Real.sqrt (S/t)*Real.sqrt (S/z) = (S/t)*Real.sqrt (z/t) := by
  rw [Real.sqrt_div hS, Real.sqrt_div hS, Real.sqrt_div hz.le]
  have h1 := Real.sq_sqrt hS
  have h2 := Real.sq_sqrt hz.le
  field_simp
  nlinarith [congrArg (fun x : ℝ => z*x) h1, congrArg (fun x : ℝ => x*S) h2]

theorem signedSum (a b x y : ℝ) :
    ((a-x)^2-y^2)*b = a^2*b - 2*a*b*x + (x^2-y^2)*b := by ring

end BOC.SharpShift
#print axioms BOC.SharpShift.hit
#print axioms BOC.SharpShift.marginal
#print axioms BOC.SharpShift.realPart
#print axioms BOC.SharpShift.scale
#print axioms BOC.SharpShift.signedSum
