import Mathlib

namespace BOC.HeightMarshTit

theorem overlap (m n i j k l : ℤ) (ne : m ≠ n) (e : m-i=n-j) (f : m-k=n-l)
    (h : i-j ≠ 0 → i-j=k-l → i=k ∧ j=l) : i=k ∧ j=l := by
  apply h <;> omega

theorem meet (m n i j : ℤ) (h : m-i=n-j) : m=n+(i-j) := by omega

theorem packing (a b x y u v : ℤ) (h : a+(x-y)=b+(u-v)) :
    a-b=(u-v)-(x-y) := by omega

theorem outside (a e f : ℤ) (ha : |a| = 1) (he : 0 ≤ e ∧ e ≤ 1)
    (hf : 0 ≤ f ∧ f ≤ 1) : |a*e-a*f| ≤ 1 := by
  rw [← mul_sub, abs_mul, ha, one_mul, abs_le]; omega

theorem edit (u v w : ℤ) : (u-w)+(w-v)=u-v := by ring

theorem cover (x r k : ℕ) (h : x ≤ k*(r*r)*(r*r)) : x ≤ k*r^4 := by
  convert h using 1
  ring

#print axioms overlap
#print axioms meet
#print axioms packing
#print axioms outside
#print axioms edit
#print axioms cover

end BOC.HeightMarshTit
