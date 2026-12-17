import Mathlib

namespace BOC.HeightSnipe

theorem residues : ∀ a s u : ZMod 3, a ≠ 0 → s ≠ 0 → u+s ≠ 0 → a-u ≠ 0 →
    (s=a ∧ u=0) ∨ (s= -a ∧ (u=0 ∨ u= -a)) := by decide

theorem onlyShift : ∀ a s u : ZMod 3, a ≠ 0 → s=a → u=0 → u+s ≠ 0 ∧ a-u ≠ 0 := by decide

theorem dead : ∀ u s : ZMod 3, s ≠ 0 → u+s ≠ 0 → -u ≠ 0 → u=s := by decide

theorem centered (x y a m : ℝ) : (x-m*a)+(y-m*(-a))=x+y := by ring

theorem split (c p q : ℝ) :
    (c-p/2-q/2)/2-(-p/2-q/4)=c/2+p/4 := by ring

theorem ratio (t l c p q : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : l=c-p/2-q/2) :
    p/4 ≤ t*l-(-p/2-q/4) := by
  by_cases h : 0 ≤ l
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr (le_of_not_ge h))]

theorem pool (a b : ℤ) :
    2*max a 0+2*max b 0-2*max (a+b) 0 =
    2*min (max a 0) (max (-b) 0)+2*min (max b 0) (max (-a) 0) := by omega

theorem loss (a b x : ℤ) (h : x ≤ a) :
    2*x ≤ 2*max a 0+2*max b 0 := by omega

#print axioms residues
#print axioms onlyShift
#print axioms dead
#print axioms centered
#print axioms split
#print axioms ratio
#print axioms pool
#print axioms loss

end BOC.HeightSnipe
