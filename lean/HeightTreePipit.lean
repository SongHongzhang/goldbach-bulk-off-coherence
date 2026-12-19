import Mathlib

namespace BOC.HeightTreePipit

theorem comparison (m f g d s a : ℝ) (h : d=f-g) :
    (m-d)-(s-a-f)=g-(s-a-m) := by linarith

theorem low (b t w L e : ℝ) (ht : -e ≤ t) (hw : w ≤ L)
    (he : 0 ≤ e) (hb : b ≤ e*w) : b-t ≤ e*L+e := by
  nlinarith

theorem high (b t w u : ℝ) (hw : w ≤ u) (hb : b ≤ w) (ht : u ≤ t) :
    b-t ≤ 0 := by linarith

theorem reflection (x y v : ℝ) (h : v=x+y) (hv : v ≠ 0) :
    x/v+y/v=1 := by rw [← add_div, ← h, div_self hv]

theorem scale (x : ℝ) (hx : 1-2*x ≠ 0) :
    (1+2*x)/(1-2*x)-1=4*x/(1-2*x) := by field_simp; ring

theorem productCost (b w e k : ℝ) (hw : 0 ≤ w)
    (he : |b-k| ≤ e) : |w*b-w*k| ≤ w*e := by
  rw [← mul_sub, abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left he hw

theorem averageWitness {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (b : ℝ) (h : s.card*b ≤ ∑ i ∈ s, f i) :
    ∃ i ∈ s, b ≤ f i := by
  by_contra! ht
  have hu := Finset.sum_lt_sum_of_nonempty hs ht
  simp only [Finset.sum_const,nsmul_eq_mul] at hu
  exact (not_lt_of_ge h) hu

theorem obstruction (b g v z : ℝ) (hg : b ≤ g) (hv : v ≤ b/4) (hz : z ≤ b/4) :
    b/2 ≤ g-v-z := by linarith

#print axioms comparison
#print axioms low
#print axioms high
#print axioms reflection
#print axioms scale
#print axioms productCost
#print axioms averageWitness
#print axioms obstruction

end BOC.HeightTreePipit
