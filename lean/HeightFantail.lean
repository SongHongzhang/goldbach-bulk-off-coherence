import Mathlib

namespace BOC.HeightFantail

theorem doubleDensity (p b : ℝ) (hp : 1 < p) :
    (1-1/p)^2*(1+(p*b-1)/(p-1)^2) = 1-(2-b)/p := by
  have h : p ≠ 0 := by linarith
  have h1 : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem collision (p b : ℝ) (hp : 1 < p) (hb : b = 0 ∨ b = 1) :
    |b/p-1/p^2| ≤ b/p + 1/p^2 := by
  have h : 0 ≤ b := by rcases hb with h|h <;> linarith
  have h1 : 0 ≤ b / p := by positivity
  have h2 : 0 ≤ 1 / p ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem centered (l d f k : ℝ) :
    l^2-2*l+1+k-(d+f)*(l-1)+d*f = (l-1-d)*(l-1-f)+k := by ring

theorem subtractAxes (m s a b k : ℝ) :
    m*s-(m*a)-(m*b)+m*(a*b+k) =
    m*(s-1)+m*((a-1)*(b-1)+k) := by ring

theorem residual (r s a b c d : ℝ) :
    r-a-b+c-(s-a-b+d) = r-s+(c-d) := by ring

theorem combinedError (x y z e : ℝ) (hx : |x| ≤ e) (hy : |y| ≤ e) (hz : |z| ≤ e) :
    |x-y-z| ≤ 3*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem independent (x y u v r : ℝ) :
    (r+x*y)-(r+x*v)-(r+u*y)+(r+u*v)=(x-u)*(y-v) := by ring

theorem weighted (x y u v r s : ℝ) :
    x*(r+u)+y*(s+v)-(x*u+y*v) = x*r+y*s := by ring

theorem weightedError (j c a b e : ℝ) (hj : j=c+a-b+e)
    (hu : b-a ≤ c+1/2304) (he : -(1/2304) ≤ e) :
    -(1/1152) ≤ j := by linarith

theorem massDrift (x a b y : ℝ) :
    (x+y-a)*(x+y-b)-((x-a)*(x-b)) = y*(2*x+y-a-b) := by ring

#print axioms doubleDensity
#print axioms collision
#print axioms centered
#print axioms subtractAxes
#print axioms residual
#print axioms combinedError
#print axioms independent
#print axioms weighted
#print axioms weightedError
#print axioms massDrift
end BOC.HeightFantail
