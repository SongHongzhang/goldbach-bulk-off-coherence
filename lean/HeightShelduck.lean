import Mathlib

namespace BOC.HeightShelduck

theorem pell (u v : ℤ) :
    (161*u+360*v)^2-5*(72*u+161*v)^2 = u^2-5*v^2 := by ring

theorem residueU (x y : ℤ) :
    161*(10*x+4)+360*(4*y+3) = 10*(161*x+144*y+172)+4 := by ring

theorem residueV (x y : ℤ) :
    72*(10*x+4)+161*(4*y+3) = 4*(180*x+161*y+192)+3 := by ring

theorem normPell (y a : ℤ)
    (h : (10*y+4)^2-5*(2*a+1)^2 = -9) :
    (2*y+1)^2+y^2=a*(a+1) := by
  nlinarith

theorem detBasis (p q r s : ℤ) :
    p*(-2*s+r)-q*(-2*r-s) =
      (p*r+q*s)-2*(p*s-q*r) := by ring

theorem mixed (p q r s : ℤ) :
    (p*r-q*s)^2+(p*s+q*r)^2=(p^2+q^2)*(r^2+s^2) := by ring

theorem gaussianFactor (p q : ℤ) :
    (-2*p-q)^2+(p-2*q)^2=5*(p^2+q^2) := by ring

theorem costScale (p n e a : ℝ) (hp : 0 ≤ p) (hn : 0 ≤ n)
    (he : e ≤ n*p*a^2+n*p) (ha : 1 ≤ a) : e ≤ 2*n*p*a^2 := by
  have h : 1 ≤ a^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hn hp)]

#print axioms pell
#print axioms residueU
#print axioms residueV
#print axioms normPell
#print axioms detBasis
#print axioms mixed
#print axioms gaussianFactor
#print axioms costScale

end BOC.HeightShelduck
