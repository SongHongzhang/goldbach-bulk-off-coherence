import Mathlib

namespace BOC.HeightBraid

variable {A : Type*} [AddCommGroup A]

theorem shear (f : A →+ A) (x y : A) :
    (y + f x) - f x = y := by abel

theorem involute (f : A →+ A) (x y : A) :
    (x + f y - f y, y) = (x, y) := by simp

theorem schur (f : A →+ A) (x y : A) :
    (y - x) + (x + f y - y) = f y := by abel

theorem block (f : A →+ A) (x y z w : A) :
    ((x+w)-(x+z)) + ((y+z+f w)-(y+w)) = f w := by abel

theorem moved (x y t : ℝ) (ht : 0 ≤ t) (hx : x ≤ y) :
    (1+t)*x ≤ (1+t)*y := by
  exact mul_le_mul_of_nonneg_left hx (by linarith)

theorem wire (x y z h a b t : ℝ) (hu : y ≤ x + t*a)
    (hl : z - t*b ≤ y) (he : h=a+b) :
    h-x ≤ (h+t*a)-y ∧ (h+t*a)-y ≤ (1+t)*h - z := by
  subst h
  constructor <;> linarith

theorem good (x y h a b t : ℝ) (hu : y ≤ x + t*a)
    (hl : (1+t)*h - t*b ≤ y) (he : h=a+b) (hx : x=h) :
    y=h+t*a := by subst x; subst h; linarith

theorem bound (L U t c : ℝ) (h : L ≤ U)
    (hu : U ≤ L + t*c) : 0 ≤ U-L ∧ U-L ≤ t*c := by
  constructor <;> linarith

theorem pair (e f t c : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (eu : e ≤ t*c) (fu : f ≤ t*c) : |e-f| ≤ t*c := by
  rw [abs_le]; constructor <;> linarith

theorem scale (m g t : ℝ) (hm : 1 ≤ m) (hg : 0 < g)
    (ht : t=1/(m^2*g)) : g*m*t=1/m := by
  rw [ht]; field_simp

#print axioms shear
#print axioms involute
#print axioms schur
#print axioms block
#print axioms moved
#print axioms wire
#print axioms good
#print axioms bound
#print axioms pair
#print axioms scale

end BOC.HeightBraid
