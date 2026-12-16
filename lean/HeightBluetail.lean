import Mathlib

namespace BOC.HeightBluetail

theorem reciprocalSum {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    x⁻¹ + y⁻¹ = (x+y)/(x*y) := by field_simp; ring

theorem products {K : Type*} [Field K] (x y z w : K)
    (hs : x+y = z+w) (hn : x+y ≠ 0)
    (he : (x+y)/(x*y) = (z+w)/(z*w))
    (hxy : x*y ≠ 0) (hzw : z*w ≠ 0) : x*y=z*w := by
  rw [← hs] at he
  exact mul_left_cancel₀ hn ((div_eq_div_iff hxy hzw).mp he).symm

theorem roots {K : Type*} [Field K] (x y z w : K)
    (hs : x+y=z+w) (hp : x*y=z*w) : z=x ∨ z=y := by
  have h : (z-x)*(z-y)=0 := by linear_combination -z * hs + hp
  simpa only [mul_eq_zero, sub_eq_zero] using h

theorem simultaneous {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (a b : K) (hab : a=b*(x⁻¹+y⁻¹)) :
    a*x*y=b*(x+y) := by
  rw [hab, reciprocalSum x y hx hy]
  field_simp

theorem lift (a b x y k p : ℤ) (h : a*x*y-b*(x+y)=k*p) :
    (a*x-b)*(a*y-b)=b^2+a*k*p := by linear_combination a * h

theorem nonzeroLift (a b k p : ℤ) (hb : ¬ p ∣ b^2) :
    b^2+a*k*p ≠ 0 := by
  intro h
  apply hb
  exact ⟨-a*k, by linarith⟩

theorem ratio (p m n e : ℝ) (hm : 0 < m) (hn : 0 < n) :
    n^3*p*e/(m*n)^4 = (p/(m*n))*(e/m^3) := by field_simp

theorem energyExponent (m : ℝ) (hl : 1/10 ≤ m) (hr : m ≤ 13/25) :
    max (-m) ((m-1)/2) ≤ -(1/10) := by
  exact max_le (by linarith) (by linarith)

theorem exponentSlack : (1:ℝ)/1000-1/40 < -(1/50) := by norm_num

theorem firstType : (3:ℝ)/4+2/10 < 1-1/50 := by norm_num

#print axioms reciprocalSum
#print axioms products
#print axioms roots
#print axioms simultaneous
#print axioms lift
#print axioms nonzeroLift
#print axioms ratio
#print axioms energyExponent
#print axioms exponentSlack
#print axioms firstType
end BOC.HeightBluetail
