import Mathlib

namespace BOC.HeightMallard

theorem bracket (a h b : ℤ) (ha : a ≤ h) (hb : h ≤ b) :
    a ≤ a+b-h ∧ a+b-h ≤ b ∧ h+(a+b-h)=a+b := by omega

theorem suffix (a b c h : ℤ) (hh : a ≤ b) (ht : b ≤ c+h) :
    a-h ≤ c := by omega

theorem clipped (a b c : ℤ) (h : a-b ≤ c) (hb : 0 ≤ b) :
    max 0 (a-c) ≤ b := by omega

theorem slopes (a b c r : ℤ) (h : 2*b ≤ a+c) :
    max 0 (b-r) - max 0 (a-r) ≤ max 0 (c-r) - max 0 (b-r) := by omega

theorem paid (s t u : ℤ) (h : s ≤ t) :
    0 ≤ max 0 (t-u) - max 0 (s-u) ∧
    max 0 (t-u) - max 0 (s-u) ≤ t-s := by omega

theorem dual (j k a b l r : ℤ) (h : l = j*k-b) (g : j*k-a ≤ r) :
    l-r ≤ a-b := by omega

#print axioms bracket
#print axioms suffix
#print axioms clipped
#print axioms slopes
#print axioms paid
#print axioms dual

end BOC.HeightMallard
