import Mathlib

namespace BOC.HeightBellbird

theorem outer (a b c d : ℚ) :
    (a*c)*(b*d)-(a*d)*(b*c)=0 := by ring

theorem inversePair (t x y : ℚ) (ht : t ≠ 0)
    (h1 : t*y=0) (h2 : t*x+y=0) : x=0 ∧ y=0 := by
  have hy := (mul_eq_zero.mp h1).resolve_left ht
  rw [hy,add_zero] at h2
  exact ⟨(mul_eq_zero.mp h2).resolve_left ht,hy⟩

theorem completion (a m r : ℕ) (ha : a ≤ m) (hr : r ≤ a) :
    a-r ≤ m-a ↔ 2*a ≤ m+r := by omega

theorem parts (a m c k : ℕ) (ha : a ≤ m) (hc : c ≤ a) (hk : a ≤ k*c) :
    let r := max c (2*a-m)
    r ≤ a ∧ a ≤ k*r ∧ a-r ≤ m-a := by
  dsimp
  have h : a ≤ k * max c (2*a-m) := hk.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  omega

theorem expense (b c t : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ max b t - max 0 t ∧ max b t - max 0 t ≤ b+c := by omega

theorem exact (n l s c d : ℤ) (hs : s ≤ n) (hl : l ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let w := 2*(max c (2*n-l-s)+max d (s-l))-4*(n-l)
    2*max (l-s) 0 ≤ w ∧ w ≤ 2*max (l-s) 0 + 2*(c+d) := by
  dsimp
  omega

theorem tail (t : ℝ) (ht : 2 ≤ t) :
    0 < t^2-1 ∧ t^2 ≤ 2*(t^2-1) := by constructor <;> nlinarith

#print axioms outer
#print axioms inversePair
#print axioms completion
#print axioms parts
#print axioms expense
#print axioms exact
#print axioms tail

end BOC.HeightBellbird
