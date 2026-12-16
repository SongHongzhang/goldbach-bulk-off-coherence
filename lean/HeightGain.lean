import Mathlib

namespace BOC.HeightGain

theorem cancel (a b c d u v w x y : ℝ) :
    (a+u+w+y)+(d+v+x+y)-(b+u+x+y)-(c+v+w+y) = a+d-b-c := by ring

theorem pairs (a b c d : ℝ) :
    (a+d) = (a+b+c+d)/2 + (a+d-b-c)/2 ∧
    (b+c) = (a+b+c+d)/2 - (a+d-b-c)/2 := by
  constructor <;> ring

theorem centering {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (σ : Equiv.Perm ι) : ∑ i, v (σ i) = ∑ j, v j :=
  Equiv.sum_comp σ v

theorem variance (a b c d : ℝ) :
    (a+d-b-c)^2 =
      a^2+b^2+c^2+d^2+2*(a*d+b*c-a*b-a*c-d*b-d*c) := by ring

theorem bound (s v r : ℝ) (hv : 0 ≤ v) (h : s^2 + v ≤ r^2) :
    4*s^2 ≤ 4*r^2 := by linarith

theorem spread (s t r : ℝ) (h : s^2 = 4*t^2) (hr : t^2 ≤ r^2) :
    s^2 ≤ 4*r^2 := by linarith

theorem tangent (a b : ℝ) (ha : a ≤ 1-b) (hb : 0 < b) :
    a < 1 := by linarith

theorem tilt (d : ℝ) (hd : 0 < d) (hu : d < 1) :
    (1-d/2)^2 < 1 ∧ 1-d < 1-d/2 := by constructor <;> nlinarith

theorem price (x y : ℝ) (hy : 0 ≤ y)
    (h : x^2 ≤ 4*y^2) : x ≤ 2*y := by nlinarith

theorem threshold (x y z : ℝ) (hx : x ≤ y+1/5) (hy : y ≤ z+1/5)
    (hz : z < -15) : x < -(5/2) := by linarith


theorem change (d : ℝ) :
    2*(1-d/2)*(1-d/4)-(1-d/2)^2 = 1-d/2 := by ring

theorem scale (m s v : ℝ) (hm : 0 < m) (h : v=m*s^2/2) :
    2*v/(2*m)^2=s^2/(4*m) := by rw [h]; field_simp; ring

theorem cutoff (x : ℝ) (h : x^2 ≤ 4/128) : x < 1/5 := by nlinarith

theorem orthogonal {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∑ i, a i * b i = 0) :
    ∑ i, (a i+b i)^2 = (∑ i, a i^2) + ∑ i, b i^2 := by
  simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  ring

#print axioms change
#print axioms scale
#print axioms cutoff
#print axioms orthogonal
#print axioms cancel
#print axioms pairs
#print axioms centering
#print axioms variance
#print axioms bound
#print axioms spread
#print axioms tangent
#print axioms tilt
#print axioms price
#print axioms threshold

end BOC.HeightGain
