import Mathlib

namespace BOC.HeightTuftedJay

theorem primitiveDiff (a b g f : ℝ) :
    a-b-(g-f)=(a-g)-(b-f) := by ring

theorem distortion (a b c d l r : ℝ)
    (h : l ≤ a-c ∧ a-c ≤ r) (k : l ≤ b-d ∧ b-d ≤ r) :
    |(a-b)-(c-d)| ≤ r-l := by
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,k.1,k.2]

theorem powers (i : ℕ) : (2:ℤ)^(i+1) % 3 ≠ 0 := by
  have h : ¬ (3:ℤ) ∣ 2^(i+1) := by
    intro q
    have p : Prime (3:ℤ) := by norm_num
    have := p.dvd_of_dvd_pow q
    norm_num at this
  exact fun e => h (Int.dvd_of_emod_eq_zero e)

def mark (a : ℤ) : ℤ := if 3 ∣ a then 1 else 0

theorem signs (a s : ℤ) (hs : s % 3 ≠ 0) :
    mark (a+s)+mark (a-s) = 1-mark a := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have ht : s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases ha with h|h|h <;> rcases ht with t|t <;> unfold mark <;> split_ifs <;> omega

theorem neighbors (a : ℤ) :
    mark a + mark (a+2) + mark (a+4) = 1 := by
  unfold mark
  split_ifs <;> omega

theorem mainTerm (a b c : ℝ) (h : b+c=1-a) :
    ((5/2+b/2)+(5/2+c/2))/2-(5/2+a/2)=(1-3*a)/4 := by
  linarith

theorem alternative (a b m : ℝ) (h : a+b ≤ -m) :
    a ≤ -m/2 ∨ b ≤ -m/2 := by
  by_contra! e
  linarith [e.1,e.2]

#print axioms primitiveDiff
#print axioms distortion
#print axioms powers
#print axioms signs
#print axioms neighbors
#print axioms mainTerm
#print axioms alternative

end BOC.HeightTuftedJay
