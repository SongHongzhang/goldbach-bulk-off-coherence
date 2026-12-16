import Mathlib

namespace BOC.HeightQuailfinch

theorem direction (p q z t : ℝ) (ht : t=z+p-q) :
    -t - max p q = -z - p - max (p-q) 0 := by
  rcases le_total p q with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : p-q ≤ 0)]
    linarith
  · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ p-q)]
    linarith

theorem missed (p q z t m : ℝ) (ht : t=z+p-q) (hm : max p q ≤ m) :
    -t-m ≤ -z-p := by linarith [le_max_right p q]

theorem rankGap (m k r e v : ℝ) (h : m-r ≤ 25*e/2)
    (g : r-k ≤ v) : m-k ≤ 25*e/2+v := by linarith

theorem volumeTail (l r k b c : ℝ)
    (h : r*(l-b) ≤ k*l + (r-k)*l/2+c) :
    (r-k)*l ≤ 2*(r*b+c) := by nlinarith

theorem scaleCost (a m k u : ℝ) (ha : 0 < a)
    (hu : a*m ≤ u) (hk : u ≤ a*k) : m ≤ k := by
  nlinarith

theorem imbalance (z w f g d e : ℝ) (h : w=z+f-g)
    (hz : |z| ≤ e) (hf : |f-g| ≤ d) : |w| ≤ e+d := by
  rw [show w=z+(f-g) by linarith]
  exact le_trans (abs_add_le _ _) (add_le_add hz hf)

theorem conditional (f g p q u v : ℝ) (hf : f=p-u) (hg : g=q-v) :
    (f-g)-(p-q)=v-u := by linarith

theorem budget (s a j f e : ℝ) (hu : j ≤ s-a-f+e)
    (hl : -1/2304 ≤ j) : f ≤ s-a+1/2304+e := by linarith

#print axioms direction
#print axioms missed
#print axioms rankGap
#print axioms volumeTail
#print axioms scaleCost
#print axioms imbalance
#print axioms conditional
#print axioms budget

end BOC.HeightQuailfinch
