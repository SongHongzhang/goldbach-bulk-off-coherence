import Mathlib

namespace BOC.HeightWaterPipit

theorem factorization (x y : ℂ) (hx : 1+x ≠ 0) (hy : 1+y ≠ 0) :
    ((1+x)*(1+y)/2)*(2*(1+x*y)/((1+x)*(1+y)))=1+x*y := by
  field_simp

theorem leftUnit (y : ℂ) (hy : 1+y ≠ 0) :
    2*(1+1*y)/((1+1)*(1+y))=1 := by
  field_simp
  ring

theorem endpoints (p q : ℤ) :
    p*q=p+q-1+(1-p)*(1-q) := by ring

theorem lower (m u v w : ℝ) (hv : 0 ≤ v) (hw : w ≤ 1/4608)
    (hu : m-u ≤ 1/4608) : m-(u+v-w) ≤ 1/2304 := by linarith

theorem gapIdentity (m d u b c : ℝ) (h : d=u+b-c) :
    m-u=(m-d)+(b-c) := by linarith

theorem signTest (m d u b c : ℝ) (h : d=u+b-c) :
    m-d=(m-u)+(c-b) := by linarith

theorem posDensity (a b k : ℝ) (h : 1/2 ≤ b) (hk : 1/32 < k)
    (ha : k^2*b ≤ a) : 1/2304 < a := by
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg k)
  nlinarith

theorem residue (n s : ℤ) (hn : n%3 ≠ 0) (hs : s%3 ≠ 0) :
    ((n+s)%3=0 ∧ (n-s)%3≠0) ∨ ((n-s)%3=0 ∧ (n+s)%3≠0) := by
  rw [Int.add_emod, Int.sub_emod]
  have a : n%3=1 ∨ n%3=2 := by omega
  have b : s%3=1 ∨ s%3=2 := by omega
  rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> norm_num

#print axioms factorization
#print axioms leftUnit
#print axioms endpoints
#print axioms lower
#print axioms gapIdentity
#print axioms signTest
#print axioms posDensity
#print axioms residue

end BOC.HeightWaterPipit
