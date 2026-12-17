import Mathlib

namespace BOC.HeightGroundjay

theorem overload (c s w : ℝ) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (ht : s ≤ w) :
    max (s+c-w) 0 ≤ c ∧ c ≤ max (s+c-w) 0+w := by
  exact ⟨max_le (by linarith) hc, by linarith [le_max_left (s+c-w) 0]⟩

theorem multiplicity (n : ℕ) : n - 1 + min n 1 = n := by omega

theorem loss (m t w : ℝ) : m-(m-t+t*w)=t*(1-w) := by ring

theorem masses (a b d r ε : ℝ) (h : a ≤ d+r) (he : |a-b| ≤ ε) :
    a+b ≤ 2*(d+r)+ε ∧ max a b ≤ d+r+ε := by
  rw [abs_le] at he
  constructor
  · linarith
  · apply max_le <;> linarith

theorem expand (f g p q : ℝ) :
    (g-(q-p))^2+2*f*(g-(q-p))-(g^2+2*f*g)
      = -(q-p)*(2*f+g+(g-(q-p))) := by ring

theorem envelope (h f g c : ℝ) (h₁ : f+g ≤ h) (h₂ : f+c ≤ h)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hc : 0 ≤ c) :
    0 ≤ 2*f+g+c ∧ 2*f+g+c ≤ 2*h := by constructor <;> linarith

theorem signed (a b x y h : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ h*a) (hb : y ≤ h*b) (hh : 0 ≤ h) :
    |x-y| ≤ h*max a b := by
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (le_max_right a b) hh]
  · linarith [mul_le_mul_of_nonneg_left (le_max_left a b) hh]

#print axioms overload
#print axioms multiplicity
#print axioms loss
#print axioms masses
#print axioms expand
#print axioms envelope
#print axioms signed

end BOC.HeightGroundjay
