import Mathlib

namespace BOC.HeightCrombec

theorem stack (d p q k r h g : ℤ) (hk : 0 ≤ k)
    (hh : p-q-d+2*k ≤ h) (hg : p-q-d+2*k ≤ g)
    (hr : h+g-3*k ≤ r) : 2*(p-q) ≤ r+2*d := by omega

theorem lower (n l s r d : ℤ) (hd : 0 ≤ d) (ha : 4*(n-l) ≤ r+d)
    (hb : 2*(2*n-l-s) ≤ r+2*d) :
    2*max (l-s) 0 ≤ r+2*d-4*(n-l) := by omega

theorem patterns (n l s : ℤ) :
    (4*(n-s)+4*(n-l))=4*(2*n-l-s) := by ring

theorem groupSize (n l s : ℤ) :
    (n-l)+(n-s)=2*n-l-s ∧ (n-l)-(n-s)=s-l := by
  constructor <;> ring

theorem pairing (m a b : ℕ) (hb : b ≤ m) :
    a-min a (m-b)=a+b-m := by omega

theorem charge (n l s : ℤ) (hs : s ≤ n) (hl : l ≤ n) :
    2*(max (2*n-l-s) 0 + max (s-l) 0)-4*(n-l)=2*max (l-s) 0 := by omega

theorem stable (a b d : ℤ) (h : a ≤ b+2*d) (hd : d ≤ 3) :
    a ≤ b+6 := by omega

#print axioms stack
#print axioms lower
#print axioms patterns
#print axioms groupSize
#print axioms pairing
#print axioms charge
#print axioms stable

end BOC.HeightCrombec
