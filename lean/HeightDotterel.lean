import Mathlib

namespace BOC.HeightDotterel

theorem smallEmbeddings (e d b r : ℝ) (hd : 0 < d) (hb : 0 < b)
    (h : r*b/2 ≤ d*e) : r/d ≤ 2*e/b := by
  rw [div_le_div_iff₀ hd hb]
  nlinarith

theorem imbalance (b l m d r : ℝ) (hb : 12*l < b) (hl : 0 ≤ l)
    (hd : 0 < d) (hh : 2*r ≤ d) (hm : 0 < m) :
    0 < (d-r)*m*b/3 - r*m*(4*l) := by
  have pos : 0 < (d-r)*(b-12*l) := mul_pos (by linarith) (by linarith)
  have h : 0 < (d-r)*b - r*(12*l) := by nlinarith
  nlinarith [mul_pos hm h]

theorem size (b d e n r : ℝ) (hb : 0 < b) (he : 0 < e)
    (hr : n ≤ r) (hd : r*b/2 ≤ d*e) : n*b/(2*e) ≤ d := by
  rw [div_le_iff₀ (by positivity : 0 < 2*e)]
  nlinarith

theorem cubic (m : ℚ) :
    4*(m*(m+1)*(2*m+1)/6)-4*(m+1)*(m*(m+1)/2)+m*(m+1)^2 =
    m*(m^2-1)/3 := by ring

theorem rowLoss (u v w a b : ℝ) (h : a ≤ b + u)
    (g : v ≥ b + w) : v-a ≥ w-u := by linarith

theorem coefficient (z p t : ℤ) (h : p ∣ z) (hz : |z| < p)
    (ht : t=z) : t = 0 := by
  subst t
  by_contra hn
  have hh : p ∣ |z| := by
    rcases le_total 0 z with ha|ha
    · rwa [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha]; exact dvd_neg.mpr h
  exact (not_le_of_gt hz) (Int.le_of_dvd (abs_pos.mpr hn) hh)

#print axioms smallEmbeddings
#print axioms imbalance
#print axioms size
#print axioms cubic
#print axioms rowLoss
#print axioms coefficient

end BOC.HeightDotterel
