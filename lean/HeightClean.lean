import Mathlib

namespace BOC.HeightClean

theorem addCancel {G : Type*} [AddCommGroup G] (a b c : G) :
    a+c = b+c ↔ a = b := add_left_inj c

theorem permute {ι G : Type*} [AddCommGroup G] (σ : Equiv.Perm ι)
    (v : ι → G) (y : G) (j : ι) :
    (v (σ (σ.symm j)) + y) - y = v j := by simp

theorem overlap (x y z : ℝ) (hu : x ≤ 2*y)
    (hz : 0 ≤ z) : x*z ≤ 2*(y*z) := by nlinarith

theorem excess (x t : ℝ) (h : t+1 < x) :
    1 ≤ max (x-t) 0 ^ 2 := by
  rw [max_eq_left (by linarith : 0 ≤ x-t)]
  nlinarith

theorem pairBound (a b r s : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r)
     (hu : a ≤ 2*r) (hv : b ≤ 2*s) : a*b ≤ 4*(r*s) := by
  nlinarith [mul_le_mul hu hv hb (by positivity)]

theorem roundLoss (z x : ℝ) (hx : z-1 ≤ x) :
    z+5/2 ≤ (4+x)-1/2 := by linarith

theorem column (n s q : ℝ) (h : -(5/2)*n ≤ s) (ht : s+5/2*n ≤ q) : 0 ≤ q := by
  linarith

theorem capacity (m b k : ℝ) (hp : 0 ≤ m) (hb : 4 ≤ b) (hk : 1 ≤ k)
    (hu : m ≤ 18*k*b^2) : 2*k^2*m^2 ≤ (2*k*b)^8 := by
  have hmk : 1 ≤ k^4 := one_le_pow₀ hk
  have hmb : (4:ℝ)^4 ≤ b^4 := by gcongr
  calc
    _ ≤ 2*k^2*(18*k*b^2)^2 := by gcongr
    _ = 648*k^4*b^4 := by ring
    _ ≤ (256*k^4*b^4)*(k^4*b^4) := by
      have h : 648 ≤ 256*k^4*b^4 := by nlinarith
      rw [mul_assoc (648:ℝ)]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem half (p q : ℝ) (h : 3/4 ≤ p) (hu : p*2/3 ≤ q) : 1/2 ≤ q := by linarith

theorem bad (p d : ℝ) (h : p ≤ d) (hd : d < 1/2) : p < 1/2 := h.trans_lt hd


#print axioms addCancel
#print axioms permute
#print axioms overlap
#print axioms excess
#print axioms pairBound
#print axioms roundLoss
#print axioms column
#print axioms capacity
#print axioms half
#print axioms bad

end BOC.HeightClean
