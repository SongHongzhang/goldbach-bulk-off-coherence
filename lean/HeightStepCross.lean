import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepCross

theorem cross (p z k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    (p+z)/(1+k*l)-p=(z-k*l*p)/(1+k*l) := by
  have h : 0 < 1+k*l := by linarith [mul_nonneg hk hl]
  field_simp
  ring

theorem perturb {R : Type} [CommRing R] (x y k l u v : R) :
    (k*(x+y)+u)*(l*(x+y)+v)-k*l*(x-y)^2 =
    4*k*l*x*y+(k*v+l*u)*(x+y)+u*v := by ring

theorem sandwich (a b c p q r t e : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : |a-p| ≤ e) (hc : |c-r| ≤ e)
    (hp : q-p ≤ t) (hr : r-q ≤ t) : |b-q| ≤ e+t := by
  rw [abs_le] at ha hc ⊢
  constructor <;> linarith

theorem concentric (x y u v : ℝ) :
    (x*u+y*v)^2+(x*v-y*u)^2=(x^2+y^2)*(u^2+v^2) := by ring

theorem modulus (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c^2 + d^2 = (a*b)^2) : c ≤ a*b := by
  nlinarith [mul_nonneg ha hb, sq_nonneg d]

theorem phase (x y a b c d : ℝ) :
    (x^2-y^2)*((x+a)*(x+c)-(y+b)*(y+d))+2*x*y*((x+a)*(y+d)+(y+b)*(x+c)) =
    (x^2+y^2)*(x^2+y^2+x*(a+c)+y*(b+d))+
    (x^2-y^2)*(a*c-b*d)+2*x*y*(a*d+b*c) := by ring

theorem shell (a b t u : ℝ) (h : a+b=1) (hu : t ≤ u) :
    t ≤ u*a^2+2*t*a*b+t*b^2 := by
  calc
    t = t*(a+b)^2 := by rw [h]; ring
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg a)]

theorem budget (x z t : ℝ) (hb : |z| ≤ t) :
    x - t ≤ |x-z| := by
  linarith [le_abs_self (x-z),le_abs_self z]

#print axioms cross
#print axioms perturb
#print axioms sandwich
#print axioms concentric
#print axioms modulus
#print axioms phase
#print axioms shell
#print axioms budget

end BOC.HeightStepCross
