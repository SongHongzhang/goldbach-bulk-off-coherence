import Mathlib

namespace BOC.HeightSaddleback

open Matrix

theorem gap (L a b : ℤ) (ha : 3*L ≤ 2*a) (hb : 2*b ≤ 13*L) :
    L ≤ a+6*L-b := by omega

theorem full (a b c m : ℕ) (h : a+m ≤ b) :
    5^m * 5^a ≤ (5^a + 5^b + 5^c : ℕ) := by
  rw [← pow_add, Nat.add_comm m a]
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) h)
    (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem rotate (a b c : ℤ) :
    (![a,b,c] ᵥ* !![0,0,1; 1,0,0; 0,1,0]) 0 = b ∧
    (![a,b,c] ᵥ* !![0,1,0; 0,0,1; 1,0,0]) 0 = c := by
  simp [vecMul, dotProduct, Fin.sum_univ_succ]

theorem product (α : Type*) (s : Finset α) (a : α → ℕ) :
    (∏ i ∈ s, (5:ℕ)^(a i)) = 5^(∑ i ∈ s, a i) := by
  rw [Finset.prod_pow_eq_pow_sum]

theorem scalar (x y s a b : ℝ) (h : x+y ≤ s) (k : a+b ≤ x+y) :
    a+b ≤ s := by linarith

theorem width (h l d n : ℝ) (hl : 0 < l) (hn : 0 < n) :
    h^2/(2*n*l)*(d*l)=h^2*d/(2*n) := by field_simp

#print axioms gap
#print axioms full
#print axioms rotate
#print axioms product
#print axioms scalar
#print axioms width

end BOC.HeightSaddleback
