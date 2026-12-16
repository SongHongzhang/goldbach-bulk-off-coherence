import Mathlib

namespace BOC.HeightJet

def depth (k t : ℤ) : ℤ := if t < 0 then k else min t k

theorem hits (N c r : ℤ) (hc : c = 0 ∨ c = 1) (hr : 0 ≤ r) (hb : r ≤ N) :
    -N ≤ N*c-r ∧ N*c-r ≤ N := by
  rcases hc with rfl|rfl <;> simp <;> omega

theorem intercept (k t : ℤ) (ht : t ≤ k) :
    (k+1)*depth k t-k*depth (k+1) t = max t 0 := by
  unfold depth
  by_cases hs : t < 0
  · simp only [hs, ite_true, max_eq_right hs.le]
    ring
  · simp only [hs, ite_false, min_eq_left ht, min_eq_left (show t ≤ k+1 by omega),
      max_eq_left (le_of_not_gt hs)]
    ring

theorem recover (k t : ℤ) (lo : -k ≤ t) (hi : t ≤ k) :
    (k+1)*(depth k t - depth k (-t)) -
      k*(depth (k+1) t - depth (k+1) (-t)) = t := by
  have a := intercept k t hi
  have b := intercept k (-t) (by omega)
  have c : max t 0 - max (-t) 0 = t := by omega
  linear_combination a - b + c

theorem signGap (k t : ℤ) (h : 0 < t) (ht : t ≤ k) :
    depth k t - depth k (-t) = t-k := by
  unfold depth
  simp [min_eq_left ht, not_lt.mpr h.le, h]

theorem aggregate {ι : Type*} (s : Finset ι) (k : ℝ) (x y t l : ι → ℝ)
    (h : ∀ i ∈ s, (k+1)*x i-k*y i=t i) :
    (k+1)*(∑ i ∈ s, x i*l i)-k*(∑ i ∈ s, y i*l i) = ∑ i ∈ s, t i*l i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [← h i hi]; ring

theorem unitPivot {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (h : padicNorm p b < padicNorm p a) :
    padicNorm p (a+b)=padicNorm p a := by
  rw [padicNorm.add_eq_max_of_ne h.ne', max_eq_left h.le]

theorem pairFactor (x t y : ℚ) (hx : x ≠ 0) (hp : x+t ≠ 0) (hm : x-t ≠ 0) :
    (1+y/(x+t))*(1+y/(x-t)) - (1+y/x)^2 =
      t^2*y*(2*x+y)/(x^2*(x+t)*(x-t)) := by
  field_simp
  ring

theorem common (a b c d e : ℝ) :
    (a+e)-(b+e) - ((c+e)-(d+e)) = a-b-(c-d) := by ring

#print axioms hits
#print axioms intercept
#print axioms recover
#print axioms signGap
#print axioms aggregate
#print axioms unitPivot
#print axioms pairFactor
#print axioms common
end BOC.HeightJet
