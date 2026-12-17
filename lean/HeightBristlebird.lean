import Mathlib

namespace BOC.HeightBristlebird

theorem firstColumn (a b c d : ℤ) :
    (a^2+b^2-c^2-d^2)^2+(2*(b*c+a*d))^2+(2*(b*d-a*c))^2 =
    (a^2+b^2+c^2+d^2)^2 := by ring

theorem orthogonal (a b c d : ℤ) :
    (a^2+b^2-c^2-d^2)*(2*(b*c-a*d))+
    (2*(b*c+a*d))*(a^2-b^2+c^2-d^2)+
    (2*(b*d-a*c))*(2*(c*d+a*b)) = 0 := by ring

theorem selector (u r x y z : ℤ) (h : u*r=u) :
    (r-u)*x+(1-r)*y+u*z = u*z+(1-u)*((1-r)*y+r*x) := by
  linear_combination (x-y)*h

theorem rankRead (d n b c : ℤ) :
    3*(2*d-2*n)+b+(n-c)=6*d-5*n+(b-c) := by ring

theorem spectrum (t : ℝ) :
    1+t+t^2-3*t=(1-t)^2 := by ring

theorem loss (d n b c t : ℝ) :
    3*(2*d-2*n)+3*t*(2*n-(n+b-c))+(1+t+t^2)*(n+b-c)
    = 6*d-6*n*(1-t)+(1-t)^2*(n+b-c) := by ring

theorem noPlanar {F : Type*} [Field F] (ns : ∀ t : F, t^2 ≠ -1)
    (x y : F) (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  by_cases hy : y = 0
  · rw [hy, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    exact ⟨eq_zero_of_pow_eq_zero h,hy⟩
  · exfalso
    apply ns (x/y)
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]
    linear_combination h

theorem transfer (j s a h n r : ℝ) (hn : 0 < n)
    (e : j=n*(s-a)+h*r) (b : -(n*(s-a+1/2304)) ≤ h*r) :
    -n/1152 ≤ j := by linarith

#print axioms firstColumn
#print axioms orthogonal
#print axioms selector
#print axioms rankRead
#print axioms spectrum
#print axioms loss
#print axioms noPlanar
#print axioms transfer

end BOC.HeightBristlebird
