import Mathlib

namespace BOC.HeightMoorhen

def num (v n w d p r b c l j : ℤ) : ℤ :=
  v+v*(n-w)*b*d*p+n*(j-v*l)*c*p*r

theorem integerPhase (v n w d p r b c l j i : ℤ)
    (h : w*d*p*b=1+n*r*i) : n ∣ num v n w d p r b c l j := by
  refine ⟨v*b*d*p-v*r*i+(j-v*l)*c*p*r, ?_⟩
  unfold num
  linear_combination -v*h

theorem atP (v n w d p r b c l j x : ℤ)
    (h : n*x=num v n w d p r b c l j) : p ∣ n*x-v := by
  refine ⟨v*(n-w)*b*d+n*(j-v*l)*c*r, ?_⟩
  rw [h]
  unfold num
  ring

theorem atR (v n w d p r b c l j x i : ℤ)
    (h : n*x=num v n w d p r b c l j) (hb : w*d*p*b=1+n*r*i) :
    r ∣ n*(w*x-v) := by
  refine ⟨v*(n-w)*n*i+w*n*(j-v*l)*c*p, ?_⟩
  unfold num at h
  linear_combination w*h+v*(n-w)*hb

theorem atD (v n w d p r b c l j x i k : ℤ)
    (h : n*x=num v n w d p r b c l j) (hc : p*r*c=1+d*i)
    (hl : n*l=1+d*k) : d ∣ n*(x-j) := by
  refine ⟨v*(n-w)*b*p+n*(j-v*l)*i-v*k, ?_⟩
  unfold num at h
  linear_combination h+n*(j-v*l)*hc-v*hl

theorem centerZero (p r d : ℝ) (hp : 0 < p) (hr : 0 < r) (hd : 0 < d) :
    1/(d*p*r)-1/r*(1/(d*p))-1/p*(1/(d*r))+1/(p*r)*(1/d)=0 := by
  field_simp
  ring

theorem split (x y : ℝ) : (x-y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x+y)]

theorem exponentOne (a b : ℝ) :
    -a+19/20*b+17/20*(2*a+b-1)+19/20*a =
    33/20*a+9/5*b-17/20 := by ring

theorem exponentTwo (a b : ℝ) :
    -a+7/8*(a+b)+(2*a+b-1)=15/8*(a+b)-1 := by ring

theorem powerCheck (a b : ℝ) (ha : a ≤ 513/1000) (hb : b ≤ 3/2000) :
    33/20*a+9/5*b-17/20 ≤ -17/20000 ∧ 15/8*(a+b)-1 < -3/100 := by
  constructor <;> linarith

theorem smallFrequency (a b : ℝ) (ha : 499/1000 ≤ a) (hb : b ≤ 3/2000) :
    -a/20+19*b/20 < -2/100 ∧ -a/8+7*b/8 < -2/100 := by
  constructor <;> linarith

#print axioms integerPhase
#print axioms atP
#print axioms atR
#print axioms atD
#print axioms centerZero
#print axioms split
#print axioms exponentOne
#print axioms exponentTwo
#print axioms powerCheck
#print axioms smallFrequency

end BOC.HeightMoorhen
