import Mathlib

namespace BOC.HeightIbisbill

theorem majority (x y z : ℤ) (hx : x=1 ∨ x = -1)
    (hy : y=1 ∨ y = -1) (hz : z=1 ∨ z = -1) :
    4*(if x+y+z < 0 then 1 else 0) = 2-(x+y+z)+x*y*z := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> norm_num

theorem common (a b c x y z : ℕ)
    (h : 2 ≤ a+b+c) (g : 2 ≤ x+y+z)
    (h₁ : a+x ≤ 1) (h₂ : b+y ≤ 1) (h₃ : c+z ≤ 1) : False := by omega

theorem barrier (u r n l s d : ℤ)
    (hu : 4*u=2*d-4*(n-l)+4*(n-s))
    (hr : r ≤ 2*(d-u)) (hb : r ≤ d) :
    2*max (l-s) 0 ≤ d-r := by omega

theorem exact (p b l s : ℤ) (h : p-b=s-l) :
    2*(b-min p b)=2*max (l-s) 0 := by omega

theorem first (n l s : ℤ) (hl : l ≤ n) (hs : s ≤ n) :
    0 ≤ 2*n-l-s := by omega

theorem gram {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (v : J → ℝ) :
    M.transpose.mulVec (M.mulVec v) = 0 ↔ M.mulVec v = 0 := by
  rw [Matrix.mulVec_mulVec]
  simpa using Matrix.conjTranspose_mul_self_mulVec_eq_zero M v

theorem slot (x y : ℚ) :
    ((1+x)/2)*((1+y)/2) = (1+x+y+x*y)/4 := by ring

theorem affine (x v : ℚ) (h : v=0 ∨ v=1) :
    x*v + (1-x)*(1-v) = (2*v-1)*x+(1-v) := by
  rcases h with rfl|rfl <;> ring

#print axioms majority
#print axioms common
#print axioms barrier
#print axioms exact
#print axioms first
#print axioms gram
#print axioms slot
#print axioms affine

end BOC.HeightIbisbill
