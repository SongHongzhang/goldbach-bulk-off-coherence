import Mathlib

namespace BOC.HeightCappedJay

theorem traceSquare (x : ℤ) :
    (x^2-2)-(3^2-2)=(x-3)*(x+3) := by ring

theorem traceCube (x : ℤ) :
    (x^3-3*x)-(3^3-3*3)=(x-3)*(x^2+3*x+6) := by ring

theorem recover (d u v l e : ℤ) (h : 2*e=u^2-v) :
    2*(d*(e+3*(l-1)*u+9*(l*(l-1)/2:ℚ))) -
      6*(l-1:ℚ)*d*u - 9*l*(l-1:ℚ)*d + d*v = (d:ℚ)*u^2 := by
  have g : 2*(e:ℚ)=(u:ℚ)^2-v := by exact_mod_cast h
  linear_combination (d:ℚ) * g

theorem shifted (l a b z : ℤ) :
    a^2*(b*(z^2-2)+2*l)-b*(a*z)^2-2*(l-b)*a^2=0 := by ring

theorem centered (l a b z : ℤ) :
    a^2*(l*z^2)-b*(l*z)^2-2*(l-b)*a^2 =
      -l*(l*b-a^2)*z^2+2*(b-l)*a^2 := by ring

theorem variance (l a b z : ℤ) :
    l*(b*(z^2-2)+2*l)-(a*z)^2 =
      (l*b-a^2)*z^2-2*l*(b-l) := by ring

theorem shear (v w m : ℤ) : (v+m*w)+(-m)*w=v := by ring

#print axioms traceSquare
#print axioms traceCube
#print axioms recover
#print axioms shifted
#print axioms centered
#print axioms variance
#print axioms shear

end BOC.HeightCappedJay
