import Mathlib

namespace BOC.HeightTuraco

theorem slice (a b c d : ℝ) : (a+b+c)-(d+c)=(a+b)-d := by ring

theorem isolateUnit (s l a : ℝ) : s*(1-1/l+a)=s+s*a-s/l := by ring

theorem shortCut (x y a : ℝ) (hx : x ≤ 1) (hy : y ≤ 513/1000)
    (ha : a ≤ 0) :
    x/2+y/4-13/20+a ≤ -87/4000 := by linarith

theorem exponent (s y : ℝ) (hs : s ≤ 1026/1000) (hy : y ≤ 526/1000) :
    7*s/10+y/4-17/20 ≤ -3/10000 ∧
    7*s/8+y/8-1 ≤ -365/10000 := by
  constructor <;> linarith

theorem density (s v l r b : ℝ) :
    s*v^2*(l-r)-s*v*(v*(l-r)-b)=s*v*b := by ring

theorem margin (p f a b : ℝ) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (h : p+f=a+b) : -a ≤ p-a ∧ p-a ≤ b := by
  constructor <;> linarith

theorem mixed (a b c u v : ℝ) :
    (a+2*b)-(c+2*u)=a-c-2*((u+v-b)-v) := by ring

theorem transfer (g p f a : ℝ) (h : g+p=a-f) :
    g^2=(a-f)^2-2*(a-f)*p+p^2 := by
  rw [← h]
  ring

theorem centers (m d v k : ℝ) :
    (m+1-v*d)^2+k-2*(m+1-v*d)=(m-v*d)^2+k-1 := by ring

#print axioms slice
#print axioms isolateUnit
#print axioms shortCut
#print axioms exponent
#print axioms density
#print axioms margin
#print axioms mixed
#print axioms transfer
#print axioms centers

end BOC.HeightTuraco
