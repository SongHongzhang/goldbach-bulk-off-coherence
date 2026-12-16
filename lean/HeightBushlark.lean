import Mathlib

namespace BOC.HeightBushlark

theorem oddFactor (p : ℝ) (hp : 2 < p) :
    (1/(p-2))/(1+1/(p-2)) = 1/(p-1) := by
  have h : 0 < p-2 := by linarith
  have h' : 0 < p-1 := by linarith
  field_simp
  ring

theorem localRatio (p : ℝ) (hp : 2 < p) :
    p/(p-1)^2 = (1-1/(p-1)^2)/(p-2) := by
  have h : 0 < p-2 := by linarith
  have h' : 0 < p-1 := by linarith
  field_simp
  ring

theorem tailWeight (v t l e k : ℝ) (hl : 0 < l) (ht : l*t ≤ e)
    (he : e ≤ v*k) : t ≤ v*k/l := by
  rw [le_div_iff₀ hl]
  nlinarith

theorem recovery (s v c w t x : ℝ) (hc : 0 ≤ c)
    (hs : s = 2*c*v) (hw : w = v-t) (hx : x ≥ 2*c*w) :
    s-x ≤ 2*c*t := by nlinarith

theorem direction (p r l a z : ℝ) (h : z = p-r-a+l) :
    p-z = r+a-l := by linarith

theorem slopeCost (s a z : ℝ) (ha : 2*a ≤ s) (hb : s ≤ 2*(a+1)) :
    |(2*a+1-s)*z| ≤ |z| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg z) (abs_le.mpr (by constructor <;> linarith))

theorem signedBudget (s b p q e u v w : ℝ) (hq : s-u ≤ q)
    (he : max p q-v ≤ e) : s-b+(p-q)-e+w ≤ -b+u+v+w := by
  linarith [le_max_left p q]

theorem gap (s b r e : ℝ) (hs : 1 ≤ s) (hb : s/2-e ≤ b)
    (hr : r ≤ -b+e) (he : e ≤ s/12) : r ≤ -1/3 := by linarith

#print axioms oddFactor
#print axioms localRatio
#print axioms tailWeight
#print axioms recovery
#print axioms direction
#print axioms slopeCost
#print axioms signedBudget
#print axioms gap

end BOC.HeightBushlark
