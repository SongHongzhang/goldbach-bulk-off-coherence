import Mathlib

namespace BOC.HeightPiha

theorem subtraction (A B P F : ℝ) (e : A=P+B) :
    B*F=A*F-P*F := by rw [e]; ring

theorem localUnit (l r : ℝ) (hl : 1 < l) :
    (1-r/l)/(1-1/l)=1-(r-1)/(l-1) := by
  have h : l ≠ 0 := by linarith
  have h' : l-1 ≠ 0 := by linarith
  field_simp
  ring

theorem gate (a b u r : ℝ) :
    a*u+b*(1-r)=a*u-b*r+b := by ring

theorem cost (L S m Q : ℝ) (h : L=S*(1+m)-Q) :
    S*m-L=Q-S := by linarith

theorem normal (M D C I V Z : ℝ) (hd : D ≠ 0) (hv : V ≠ 0)
    (e : M=C/V*I-Z) :
    M/(2*D) - D/V*I = (C-2*D^2)/(2*D*V)*I-Z/(2*D) := by
  rw [e]
  field_simp
  ring

theorem pairScale (V n h : ℝ) (hv : V ≠ 0) :
    (n*V^2*h^4)/(2*V^2)=n*h^4/2 := by field_simp

theorem direction (a b c d : ℝ) :
    (b-a)-(d-c)=(c-a)-(d-b) := by ring

#print axioms subtraction
#print axioms localUnit
#print axioms gate
#print axioms cost
#print axioms normal
#print axioms pairScale
#print axioms direction

end BOC.HeightPiha
