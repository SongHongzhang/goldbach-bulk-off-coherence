import Mathlib

namespace BOC.HeightFairywren

theorem signProduct (x y : ℝ) :
    (1+x)/2*((1+y)/2)-(1+x)/2*((1-y)/2)
    -(1-x)/2*((1+y)/2)+(1-x)/2*((1-y)/2) = x*y := by ring

theorem parity (n x r c : ℤ) :
    2*(n+x)-(2*r+c)=2*(n+x-r-c)+c := by ring

theorem shift (n x r j : ℤ) :
    (r+j-x)+(n+x-r)=n+j := by ring

theorem wrapped (i d h n : ℤ) (hd : d=2*h) :
    n-(i+h) ≡ n-i+h [ZMOD d] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨1, by linarith⟩

theorem combine (a b c d : ℝ) :
    2*(a/2*b+c*d)=a*b+2*c*d := by ring

theorem paired (a b c d t : ℕ) (ha : a+b=t) (hb : a+c=t)
    (hc : b+d=t) : a=d ∧ b=c := by omega

theorem localValue (d r : ℝ) :
    r+(d-2*r)/2+r/4=d/2+r/4 := by ring

theorem rawHeight (d r : ℝ) :
    r+4*(d-2*r)+16*r=4*d+9*r := by ring

theorem signedCount (d r : ℝ) : r+r-(d-2*r)=4*r-d := by ring

theorem budgetBound (s a r d h n b : ℝ)
    (g : b-n*(s-a+1/2304) ≤ h^2*(4*r-d)) :
    -(n/2304) ≤ n*(s-a)+h^2*(4*r-d)-b := by linarith

#print axioms signProduct
#print axioms parity
#print axioms shift
#print axioms wrapped
#print axioms combine
#print axioms paired
#print axioms localValue
#print axioms rawHeight
#print axioms signedCount
#print axioms budgetBound

end BOC.HeightFairywren
