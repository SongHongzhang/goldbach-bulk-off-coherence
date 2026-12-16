import Mathlib

namespace BOC.HeightCarry

theorem budget (q s v f e : ℝ) (hq : 0 < q)
    (hv : v=8*s*q+65536*f*q^2+e) (he : |e| ≤ 2*s*q)
    (h : s=q) :
    (0 ≤ f → 6*q^2 ≤ v) ∧ (f ≤ -1/3000 → v < -10*q^2) := by
  subst s
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor
  · intro hf
    nlinarith [mul_nonneg hf (sq_nonneg q)]
  · intro hf
    nlinarith [mul_le_mul_of_nonneg_right hf (sq_nonneg q)]

theorem carry (x y d : ℕ) (hd : 0 < d) :
    (x+d*y)/(2*d) = (x/d+y)/2 := by
  rw [mul_comm 2, ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left x y hd]

theorem test (x n d : ℕ) (hd : 0 < d) :
    n*d ≤ x ↔ n ≤ x/d := (Nat.le_div_iff_mul_le hd).symm

theorem width (x y n : ℕ) (hx : x < n) (hy : y ≤ n) : (x+y)/2 < n := by omega

theorem start (x y d n : ℕ) (h : x+y=2*n) (hu : 2 ≤ d) :
    n*d ≤ (n*d-n)+x+y := by
  have : n ≤ n*d := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem freeze (n d k w : ℕ) (hk : k ≤ n) (hw : 2*w ≤ d) :
    (n-k)*d + k*(d-2*w) + 2*k*w = n*d := by
  rw [Nat.sub_mul, Nat.mul_sub]
  have a := Nat.mul_le_mul_right d hk
  have b := Nat.mul_le_mul_left k hw
  rw [← Nat.mul_assoc, mul_comm 2 k, Nat.mul_assoc]
  omega

theorem pivot (n i j : ℕ) (hj : j ≤ n) : n ≤ i+(n-j) ↔ j ≤ i := by omega

theorem terminal (c : ℤ) :
    (!![2, c; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 4 := by
  rw [Matrix.det_fin_two]
  norm_num

theorem undo (x y a b c : ℤ) :
    a*x+b*y-b*(y-c*x)=(a+b*c)*x := by ring

theorem unit (n : ℚ) : n-2+1+1/4 = n-3/4 := by ring

theorem double (n : ℚ) : n-2+1/2+1/2 = n-1 := by ring

theorem separate (n : ℝ) : n-1 < n-7/8 ∧ n-7/8 < n-3/4 := by
  constructor <;> linarith

#print axioms budget
#print axioms carry
#print axioms test
#print axioms width
#print axioms start
#print axioms freeze
#print axioms pivot
#print axioms terminal
#print axioms undo
#print axioms unit
#print axioms double
#print axioms separate

end BOC.HeightCarry
