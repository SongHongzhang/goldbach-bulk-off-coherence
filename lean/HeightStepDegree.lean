import Mathlib

namespace BOC.HeightStepDegree

theorem falling (t b j : ℕ) (h : b ≤ t) :
    t*(b-j)^j ≤ t.descFactorial (j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, pow_succ, ← mul_assoc, mul_comm (t-(j+1))]
    exact Nat.mul_le_mul
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b-(j+1) ≤ b-j) j)).trans ih)
      (by omega)

theorem edgeTail {ι : Type*} (s : Finset ι) (d : ι → ℕ) (b j : ℕ) :
    (∑ i ∈ s, if b < d i then d i else 0)*(b-j)^j ≤
      ∑ i ∈ s, (d i).descFactorial (j+1) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i _
  split
  · exact falling _ _ _ (by omega)
  · simp

theorem second (t : ℕ) : t^2 = t.descFactorial 2 + t := by
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.succ_sub_one]
    ring

theorem collision (n s t y : ℤ) (h : n+s-y=n+t-y) : s=t := by omega

theorem returnEdge (n s y : ℤ) : n+s-(n+s-y)=y := by ring

theorem localSum (a b c d : ℝ) :
    a*(b+c-2*d)=a*b+a*c-2*(a*d) := by ring

theorem ends (B x y F : ℝ) (L : ℝ) (h : L ≠ 0) :
    ((L-1)*B+(F-x)-2*(F-y))/L =
    B-F/L+(-B-x+2*y)/L := by
  field_simp
  ring

theorem bracket (c e u v m h n : ℝ) (hm : m ≠ 0) (hn : n ≠ 0) :
    h^2/n*c-u-(h^2/n*(e/m)-v) = h^2/(m*n)*(m*c-e)-u+v := by
  field_simp
  ring

theorem sufficient (B T : ℝ) (h : -(1:ℝ)/4608 ≤ B)
    (he : |T-B/2| ≤ 1/9216) : -(1:ℝ)/4608 ≤ T := by
  rw [abs_le] at he
  linarith

#print axioms falling
#print axioms edgeTail
#print axioms second
#print axioms collision
#print axioms returnEdge
#print axioms localSum
#print axioms ends
#print axioms bracket
#print axioms sufficient

end BOC.HeightStepDegree
