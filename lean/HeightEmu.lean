import Mathlib

namespace BOC.HeightEmu

theorem symmetry (g f u h t w : ℝ) :
    g*h+f*w+u*t=h*g+t*u+w*f := by ring

theorem swap (a b : ℝ) (h : a=b) : a=(a+b)/2 := by linarith

theorem cells : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
    (a+b=0 ∧ a= -b) ∨ (a+b≠0 ∧ a=b ∧ a= -(a+b)) := by decide

theorem total (c p q : ℝ) :
    (-p/2-q/4)+(c-q/4)=c-(p+q)/2 := by ring

theorem divisible (c p q : ℝ) :
    (c-p)/2+(c-q)/2=c-(p+q)/2 := by ring

theorem positive (t x : ℝ) (ht : 0 ≤ t) :
    max (t*x) 0=t*max x 0 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h), mul_zero]
  · rw [max_eq_left h, max_eq_left (mul_nonneg ht h)]

theorem row (p g e : ℝ) : (p+e)+(g-e)=p+g := by ring

theorem switch (b m f k d : ℝ) :
    (b*b+d)+2*(b*(m-b))+(m-b)^2+k+2*f*b-(m^2+k+2*f*b)=d := by ring

theorem preserve (b d : ℝ) :
    1+d+(b-d)=1+b ∧ b-d+(b*b+d)=b+b*b := by constructor <;> ring

theorem feasible (b d : ℝ) (hb : 1 ≤ b) (hd : -1/2 ≤ d) (hu : d ≤ 1/2) :
    0 ≤ 1+d ∧ 0 ≤ b-d ∧ 0 ≤ b*b+d := by
  constructor
  · linarith
  constructor <;> nlinarith

#print axioms symmetry
#print axioms swap
#print axioms cells
#print axioms total
#print axioms divisible
#print axioms positive
#print axioms row
#print axioms switch
#print axioms preserve
#print axioms feasible

end BOC.HeightEmu
