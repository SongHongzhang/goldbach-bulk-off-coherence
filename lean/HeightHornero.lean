import Mathlib

namespace BOC.HeightHornero

theorem stack (p q k h r : ℤ) (hk : 0 ≤ k)
    (hh : p-q+2*k ≤ h) (hr : 2*h-3*k ≤ r) :
    2*(p-q) ≤ r := by omega

theorem reverse (p q t s r : ℤ) (ht : t+s=4*(p-q))
    (ha : 2*(p-q) ≤ r) (hb : 2*(q-p) ≤ r-s) :
    |t| ≤ 2*r-s := by rw [abs_eq_max_neg]; omega

theorem single (r s : ℤ) (ha : 0 ≤ r) (hb : s ≤ r) :
    |s| ≤ 2*r-s := by rw [abs_eq_max_neg]; omega

theorem cube (a b c d : ℝ) (h : |a|+|d| ≤ 1)
    (i : |b|+|d| ≤ 1) (j : |c|+|d| ≤ 1) (x y z t m : ℝ)
    (hs : |x|+|y|+|z| ≤ m) (ht : |t| ≤ m) :
    a*x+b*y+c*z+d*t ≤ m := by
  have aux (u v : ℝ) (hu : |u|+|d| ≤ 1) :
      u*v ≤ (1-|d|)*|v| := by
    calc
      _ ≤ |u*v| := le_abs_self _
      _ = |u| * |v| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hd : 0 ≤ 1-|d| := by linarith [abs_nonneg a]
  have hd' : d*t ≤ |d| * m := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  linarith [aux a x h,aux b y i,aux c z j,mul_le_mul_of_nonneg_left hs hd]

theorem edge (a b : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    4*(if a=1 ∧ b=1 then 1 else 0)=(if a=b then 2 else 0)+a+b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

theorem leftover (pairs singles : ℕ) (hp : pairs ≤ 28)
    (hs : singles ≤ 2*pairs+8) : 3*pairs+3*singles ≤ 276 := by omega

theorem branch (m s : ℤ) : 2*max (2*m+s+2*m) (4*m)=8*m+s+|s| := by
  rw [abs_eq_max_neg]; omega

#print axioms stack
#print axioms reverse
#print axioms single
#print axioms cube
#print axioms edge
#print axioms leftover
#print axioms branch

end BOC.HeightHornero
