import Mathlib

namespace BOC.ExteriorPole
open Finset

theorem unit (i j : ℕ) :
    min i j = 0 ↔ i = 0 ∨ j = 0 := by omega

theorem join (i j : ℕ) :
    (if min i j = 0 then (0:ℝ) else 1) =
    (if i = 0 then (0:ℝ) else 1) * (if j = 0 then (0:ℝ) else 1) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

theorem logPair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (1+u/v) = Real.log (v+u) - Real.log v := by
  rw [← Real.log_div (by positivity) hv.ne']
  congr 1
  field_simp

theorem expo {a j : ℝ} (h : a ≤ j/2+1/4) (ha : 1/2 ≤ a) :
    (a-1/2)^2/2 ≤ j^2/8 := by
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ a-1/2)
    (by linarith : a-1/2 ≤ j/2)]

theorem tail {k m : ℝ} (hm : 0 ≤ m) (hk : m ≤ k) :
    m^2/2 ≤ m*k + m*(m+1)/2 - m^2 := by nlinarith

theorem signed {p n a b : ℝ} (hp : p ≤ a) (hn : b ≤ n) :
    (1-a)-(1-b) ≤ (1-p)-(1-n) := by linarith

theorem cost {ι : Type*} (s : Finset ι) (w e : ι → ℝ) {d : ℝ}
    (h : ∀ i ∈ s, |e i| ≤ d) :
    |∑ i ∈ s, w i * e i| ≤ (∑ i ∈ s, |w i|)*d := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem combine (a b p q : ℝ) :
    (a-p)*(b-q)=a*b-(p*b+a*q-p*q) := by ring

end BOC.ExteriorPole
#print axioms BOC.ExteriorPole.unit
#print axioms BOC.ExteriorPole.join
#print axioms BOC.ExteriorPole.logPair
#print axioms BOC.ExteriorPole.expo
#print axioms BOC.ExteriorPole.tail
#print axioms BOC.ExteriorPole.signed
#print axioms BOC.ExteriorPole.cost
#print axioms BOC.ExteriorPole.combine
