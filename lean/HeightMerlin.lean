import Mathlib

namespace BOC.HeightMerlin

theorem multiplyTest (s t a b : ℤ) (ha : s ∣ a) (hb : t ∣ b) :
    s*t ∣ a*b := mul_dvd_mul ha hb

theorem shiftQuotient (t q a h r u : ℤ) (ha : a = t*q + r) :
    h*a + 2*(h-1) = (t+u)*h*q + (h*r + 2*(h-1) - u*h*q) := by
  rw [ha]
  ring

theorem reflectOrder (p k d v : ℤ) (h : d ∣ p-1) (h' : d ∣ v-p*k-1) :
    d ∣ v-1-k := by
  have h₁ := dvd_add h' (dvd_mul_of_dvd_left h k)
  convert h₁ using 1
  ring

theorem shiftOrder (p k d a : ℤ) (h : d ∣ p-1) (h' : d ∣ p*k-a-1) :
    d ∣ k-1-a := by
  have h₁ := dvd_sub h' (dvd_mul_of_dvd_left h k)
  convert h₁ using 1
  ring

theorem exceptionalIndex (p k v : ℕ) (hp : 3 ≤ p)
    (hv : p*k+2 ≤ v) : 0 < v-1-k := by
  have : k ≤ p*k := by nlinarith
  omega

theorem resonance (p k : ℤ) : p*k-(k-1)-1 = (p-1)*k := by ring

theorem powerHit {K : Type*} [CommMonoid K] (a : K) (d k : ℕ)
    (hd : a^d = 1) : a^(d*k+1) = a := by
  rw [pow_succ, pow_mul, hd, one_pow, one_mul]

theorem traceForm (x y : ℝ) :
    (x-2)*(y-2) = x*y-2*(x+y)+4 := by ring

theorem secondDifference (x y z : ℚ) (hz : z ≠ 0) :
    (x*z-2)*(y/z-2) + (x/z-2)*(y*z-2) -
    (z+1/z)*((x-2)*(y-2)) = (2-z-1/z)*(x*y+4) := by
  field_simp
  ring

theorem reflectedRows (a b c : ℝ) :
    (a*b-2)*(c-2) - b*((a-2)*(c-2)) = 2*(b-1)*(c-2) := by ring

theorem errorSum (j x m u : ℝ) (h : |j-(x-m)| ≤ 1/4608)
    (he : |x-u| ≤ 1/4608) (hu : m-1/2304 ≤ u) : -(1/1152) ≤ j := by
  linarith [(abs_le.mp h).1, (abs_le.mp he).1]

theorem placeBound (count d x : ℝ) (hd : 0 < d)
    (h : count ≤ d) (h' : count ≤ x/d) : count ≤ 0 ∨ count^2 ≤ x := by
  by_cases hh : count ≤ 0
  · exact Or.inl hh
  · exact Or.inr (by nlinarith [(le_div_iff₀ hd).mp h'])

theorem lossPair (x y a : ℝ) (h : a = x+y) :
    (a^2-x^2-y^2)/2 = x*y := by rw [h]; ring

theorem diagonals (x y u v : ℝ) :
    ((x+y)^2-(u+v)^2)/2 = x*y-u*v + (x^2+y^2-u^2-v^2)/2 := by ring

#print axioms multiplyTest
#print axioms shiftQuotient
#print axioms reflectOrder
#print axioms shiftOrder
#print axioms exceptionalIndex
#print axioms resonance
#print axioms powerHit
#print axioms traceForm
#print axioms secondDifference
#print axioms reflectedRows
#print axioms errorSum
#print axioms placeBound
#print axioms lossPair
#print axioms diagonals

end BOC.HeightMerlin
