import Mathlib

namespace BOC.HeightKookaburra

theorem state (g r u v : ℤ) (h : (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
    (u = 1 ∧ v = 1)) :
    u*g+v*r = (if u = 1 then g+r else if v = 1 then r else 0) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem selector (L v a b : ℤ) (_hl : 0 ≤ L)
    (hv : v ≤ 7*L) (ha : L ≤ a) (hb : L ≤ b) :
    min v (min (a+6*L) (b+6*L)) = v := by omega

theorem bounds (L g r : ℤ) (hg : |g| ≤ L) (hr : 2*|r| ≤ L) :
    L ≤ 4*L-2*(g+r) ∧ 4*L-2*(g+r) ≤ 7*L := by
  have h1 := abs_le.mp hg
  have h2 := le_abs_self r
  have h3 := neg_le_abs r
  omega

theorem total (L u : ℤ) :
    4*L+16*L+16*L+2*(6*L) = (4*L+8*u)+2*(22*L-4*u) := by ring

def h (k x : ℤ) := max (k-x) 0

theorem firstZone (k a b c s t : ℤ) (h₁ : k ≤ s) (h₂ : s ≤ t) :
    h k s + 2*h k t - (h k a + h k b + h k c) ≤ 0 := by
  unfold h
  omega

theorem middle (k a b c s t : ℤ) (h₁ : s ≤ k) (h₂ : k ≤ t) :
    h k s + 2*h k t - (h k a + h k b + h k c) ≤ a-s := by
  unfold h
  omega

theorem gap (k a b c s t : ℤ) (h₁ : s ≤ k) (h₂ : k ≤ t)
    (ha : a ≤ k) (hb : k ≤ b) (hc : k ≤ c) :
    h k s + 2*h k t - (h k a + h k b + h k c) = a-s := by
  unfold h
  omega

theorem lastZone (k a b c s t : ℤ) (h₁ : t ≤ k) (h₂ : s ≤ t)
    (he : a+b+c=s+2*t) :
    h k s + 2*h k t - (h k a + h k b + h k c) ≤ 0 := by
  unfold h
  omega

theorem signed (L u g r : ℤ) :
    4*L-2*(g+r)-(4*L+8*u) = -(4*u+2*g)-(4*u+2*r) := by ring

#print axioms state
#print axioms selector
#print axioms bounds
#print axioms total
#print axioms firstZone
#print axioms middle
#print axioms gap
#print axioms lastZone
#print axioms signed

end BOC.HeightKookaburra
