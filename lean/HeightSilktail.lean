import Mathlib

namespace BOC.HeightSilktail

theorem triple (a b c : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) :
    a*b*c+a+b+c=4*((if a=1 ∧ b=1 ∧ c=1 then 1 else 0)-
       (if a= -1 ∧ b= -1 ∧ c= -1 then 1 else 0)) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> decide

theorem rad (p q r v : ℕ) (h : p ≤ v+r) (h' : v ≤ q) :
    p ≤ q+r := by omega

theorem startClass (r n x : ℤ) (hn : 3 ∣ n) :
    3 ∣ 2*(n+x)-2*r ↔ 3 ∣ r-x := by omega

theorem block (a b : ℤ) (ha : a^2=1) (hb : b^2=1) :
    a*b*(-a*b)= -1 := by nlinarith [congrArg (fun t : ℤ => t*b^2) ha]

theorem lift (m n e s q : ℤ) (hs : s=n-2*m)
    (he : e=q-max (n+2*m) (4*m)) :
    q-4*m=e+max s 0 := by omega

theorem obstruction (p q t s r e u : ℤ) (ht : t+s=4*(p-q)) (h : p ≤ q+r)
    (he : r ≤ e+u) (hu : -s ≤ u) : t ≤ 4*e+5*u := by omega

theorem three (a b c v : ℝ) (h : v ≤ a+b+c) :
    v/3 ≤ max a (max b c) := by
  have h1 : a ≤ max a (max b c) := le_max_left _ _
  have h2 := (le_max_left b c).trans (le_max_right a (max b c))
  have h3 := (le_max_right b c).trans (le_max_right a (max b c))
  linarith

#print axioms triple
#print axioms rad
#print axioms startClass
#print axioms block
#print axioms lift
#print axioms obstruction
#print axioms three

end BOC.HeightSilktail
