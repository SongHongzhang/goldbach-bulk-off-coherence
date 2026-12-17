import Mathlib

namespace BOC.HeightSpoonbill

theorem pair (w x : ℝ) :
    2*(w+x)^2+(2*w-x)^2=6*w^2+3*x^2 := by ring

theorem reverse (w x : ℝ) :
    (w+x)^2+2*(2*w-x)^2=6*w^2+3*(w-x)^2 := by ring

theorem cross (w x : ℤ) :
    2*(w+x)-(2*w-x)=3*x := by ring

theorem bound (u v n m : ℤ) (hu : n ≤ u) (hv : m ≤ v) :
    6*n+3*m ≤ 6*u+3*v := by omega

theorem signRead (n m : ℤ) :
    6*n+3*(n-m)-(6*n+3*m)=3*(n-2*m) := by ring

theorem dual (n m : ℤ) :
    max (n+2*m) (4*m) - max (n+2*(n-m)) (4*(n-m)) = 3*(2*m-n) := by
  omega

theorem dualGap (n m : ℤ) :
    max (n+2*m) (4*m) + max (n+2*(n-m)) (4*(n-m))-4*n = |n-2*m| := by
  rw [abs_eq_max_neg]; omega

theorem weighted (a b u v : ℝ) :
    (2*a-b)*(2*u+v)+(2*b-a)*(u+2*v)=3*(a*u+b*v) := by ring

theorem estimate (n m c d : ℝ) (h : 6*n+3*m ≤ 2*c+d) :
    3*(n-2*m) ≥ 15*n-2*(2*c+d) := by linarith

#print axioms pair
#print axioms reverse
#print axioms cross
#print axioms bound
#print axioms signRead
#print axioms dual
#print axioms dualGap
#print axioms weighted
#print axioms estimate

end BOC.HeightSpoonbill
