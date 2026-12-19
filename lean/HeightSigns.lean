import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightSigns

theorem uniformCross (x y z t : ℝ) (B : ℝ)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) (ht : |t| ≤ B) :
    |x-y-z+t| ≤ 4*B := by
  simp only [abs_le] at hx hy hz ht ⊢
  constructor <;> linarith

theorem evenSum (a b x : ℝ) :
    ((a+x*b)^2+(a-x*b)^2)/2 = a^2+x^2*b^2 := by ring

theorem factorSigns (e f a b : ℤ) (he : e^2 = 1) (hf : f^2 = 1) :
    (e*a)*(f*b) = (e*f)*(a*b) ∧ (e*f)^2 = 1 := by
  constructor
  · ring
  · rw [mul_pow,he,hf,mul_one]

theorem noAlias (h n t : ℤ) (hn : 0 < n)
    (hh : -2*n ≤ h ∧ h ≤ 2*n) (ht : -2*n ≤ t ∧ t ≤ 2*n)
    (eq : (4*n+1) ∣ h-t) : h=t := by
  obtain ⟨k,hk⟩ := eq
  rcases lt_trichotomy k 0 with a|a|a
  · nlinarith [show k ≤ -1 by omega]
  · rw [a,mul_zero] at hk
    omega
  · nlinarith [show 1 ≤ k by omega]

theorem weightedSigns (I : Type) (S : Finset I)
    (w e : I → ℝ) (h : ∀ i ∈ S, (e i)^2 = 1) :
    ∑ i ∈ S, w i * (e i)^2 = ∑ i ∈ S, w i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i hi,mul_one]

theorem diagonalDominance (a x y w : ℝ)
    (hy : |y| < a*x)
    (hw : a*x + y = w) : 0 < w := by
  rw [abs_lt] at hy
  linarith

theorem discard (a b d u : ℝ) (h : |a| ≤ u) (hb : |b| ≤ d) :
    |a-b| ≤ u+d := by
  simp only [abs_le] at h hb ⊢
  constructor <;> linarith

theorem ratio (u v x y : ℝ) : (u+x)-(v+y) = u-v+(x-y) := by ring

#print axioms uniformCross
#print axioms evenSum
#print axioms factorSigns
#print axioms noAlias
#print axioms weightedSigns
#print axioms diagonalDominance
#print axioms discard
#print axioms ratio

end BOC.HeightSigns
