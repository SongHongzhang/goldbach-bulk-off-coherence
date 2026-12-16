import Mathlib

namespace BOC.HeightTody

theorem quadrangle (p q r s n a b c d : ℤ)
    (ha : p+q = n+a) (hb : p+s = n+b)
    (hc : r+s = n+c) (hd : r+q = n+d) :
    a+c = b+d ∧ r-p = d-a ∧ s-q = b-a := by omega

theorem monochrome (p q n a : ℤ) (hp : p%3 ≠ 0)
    (hq : q%3 ≠ 0) (hn : n%3 = 0) (ha : a%3 ≠ 0) (he : p+q = n+a) :
    p%3=q%3 ∧ (p+a)%3=0 := by
  have h : p%3 = 1 ∨ p%3 = 2 := by omega
  rcases h with h | h <;> omega

theorem noPair (a b c d : ℤ) (ha : a%3 ≠ 0)
    (hb : a%3=b%3) (hc : a%3=c%3) (hd : a%3=d%3)
    (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) :
    a+c ≠ 0 ∧ b+d ≠ 0 ∧ a-b ≠ 0 ∧ a-d ≠ 0 ∧ c-b ≠ 0 ∧ c-d ≠ 0 := by
  omega

theorem smallestPair (a b c d : ℤ) (h : a+b+c+d = 0)
    (hb : b%2=0) (hc : c%2=0) (hd : d%2=0) : a%2=0 := by omega

theorem doubleStep (a b : ℤ) (h : 2+a+b = 0)
    (ha : a%4=0) : b%4 ≠ 0 := by omega

theorem pattern (p q r s n u : ℤ)
    (ha : p+q = n+u) (hb : p+s = n-2*u)
    (hd : r+q = n+4*u) :
    r-p=3*u ∧ q-s=3*u ∧ p+s+3*u=r+q-3*u := by omega

theorem cyclePrice (n h H k : ℝ) (hH : 0 < H) (j : ℕ) :
    n * H^j * (k*h/H)^(2*j) = n * ((k*h)^2/H)^j := by
  rw [pow_mul, mul_assoc, ← mul_pow]
  congr 2
  field_simp

theorem splitCost (N a b e : ℤ) : (N*a-(b-e))-(N*a-b)=e := by ring

#print axioms quadrangle
#print axioms monochrome
#print axioms noPair
#print axioms smallestPair
#print axioms doubleStep
#print axioms pattern
#print axioms cyclePrice
#print axioms splitCost

end BOC.HeightTody
