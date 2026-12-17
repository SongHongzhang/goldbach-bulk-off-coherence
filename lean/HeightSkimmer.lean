import Mathlib

namespace BOC.HeightSkimmer

def hit (x : ZMod 7) : ZMod 2 :=
  if x=0 ∨ x=1 ∨ x=3 then 1 else 0

theorem oddCover : ∀ i j : ZMod 7,
    (∑ k : ZMod 7, hit (i+4*k)*hit (j+4*k))=1 := by decide

theorem recover (s : ℤ) :
    3*1+3*(-1)+s=s := by ring

theorem move (a b c : ℝ) (h : a+b=c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a/2+b/2| + |-(a/2+b/2)|=c := by
  rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ a/2+b/2)]
  linarith

theorem count (n m s : ℤ) (h : s=n-2*m) :
    7*n-2*(3*n+m)=s := by omega

theorem deficit (n m q r : ℤ) (h : r ≤ q-4*m) :
    r-|n-2*m| ≤ q-max (n+2*m) (4*m) := by
  rw [abs_eq_max_neg]; omega

theorem average (n r : ℕ) (h : 7*n ≤ 7*r) : n ≤ r := by omega

theorem absorb (n r s : ℝ) (h : |s| ≤ n/2) (hr : n ≤ r) :
    n/2 ≤ r-|s| := by linarith

#print axioms oddCover
#print axioms recover
#print axioms move
#print axioms count
#print axioms deficit
#print axioms average
#print axioms absorb

end BOC.HeightSkimmer
