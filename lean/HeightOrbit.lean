import Mathlib

namespace BOC.HeightOrbit

theorem compare (a : ℝ) (z : ℂ) :
    Complex.normSq ((a:ℂ) - Complex.I*z) -
      Complex.normSq ((a:ℂ) + Complex.I*z) = 4*a*z.im := by
  simp [Complex.normSq_apply]
  ring

theorem relabel {α β : Type*} [Fintype α] [CommMonoid β]
    (f : α → β) (e : Equiv.Perm α) :
    ∏ j, f (e j) = ∏ j, f j := Equiv.prod_comp e f

theorem unroll (b k x : ℤ) (hk : 0 ≤ k) (ht : k < 4*b)
    (hx : 0 ≤ x) (hu : x < 2*b) :
    (b ≤ (x+k) % (4*b) ∧ (x+k) % (4*b) < 3*b) ↔
    (b-k ≤ x ∧ x < 3*b-k) ∨ (5*b-k ≤ x ∧ x < 7*b-k) := by
  by_cases h : x+k < 4*b
  · rw [Int.emod_eq_of_lt (by omega) h]
    omega
  · have he : (x+k) % (4*b) = x+k - 4*b := by
      rw [← Int.sub_emod_right (x+k) (4*b), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he]
    omega

def count (b k : ℤ) : ℤ :=
  max 0 (min (2*b) (3*b-k) - max 0 (b-k)) +
  max 0 (min (2*b) (7*b-k) - max 0 (5*b-k))

theorem triangle (b k : ℤ) (hb : 0 < b) (hk : 0 ≤ k) (ht : k ≤ 4*b) :
    count b k = if k ≤ b then b+k else if k ≤ 3*b then 3*b-k else k-3*b := by
  unfold count
  split_ifs <;> omega

theorem first (b k : ℤ) (hb : 0 < b) (hk : 0 ≤ k) (ht : k < 4*b)
    (hs : 8*k ≤ 11*b ∧ b ≤ 2*k ∨ 21*b ≤ 8*k ∧ 2*k ≤ 7*b) :
    (8*k ≤ 11*b ∧ 3*b ≤ 2*count b k) ∨
    (21*b ≤ 8*k ∧ 2*count b k ≤ b) := by
  rw [triangle b k hb hk ht.le]
  split_ifs <;> omega

theorem robust (r t b : ℝ) (hb : 0 < b) (he : |r-t| < b/2)
    (h : 3*b ≤ 2*r ∨ 2*r ≤ b) : b < t ↔ b < r := by
  rw [abs_lt] at he
  rcases h with h | h <;> constructor <;> intro <;> linarith

#print axioms compare
#print axioms relabel
#print axioms unroll
#print axioms triangle
#print axioms first
#print axioms robust
end BOC.HeightOrbit
