import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepThin

theorem paired {ι : Type} (S : Finset ι) (a b : ι → ℝ) (r u v : ℝ)
    (ha : ∑ i ∈ S, a i = 0) (hb : ∑ i ∈ S, b i = 0)
    (h : ∀ i ∈ S, a i * b i = r) :
    ∑ i ∈ S, (1-a i*u)*(1-b i*v) = (S.card : ℝ)*(1+r*u*v) := by
  calc
    _ = ∑ i ∈ S, ((1+r*u*v)-a i*u-b i*v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← h i hi]
      ring
    _ = _ := by
      simp [Finset.sum_sub_distrib, ← Finset.sum_mul, ha, hb]

theorem square (x y : ℝ) : (x+y)^2=x^2+2*x*y+y^2 := by ring

theorem progression (t w a i u : ℤ) (ht : t=a+w*i) (hu : w ∣ u-a) :
    w ∣ t-u := by
  obtain ⟨k,hk⟩ := hu
  exact ⟨i-k, by rw [ht]; linarith⟩

theorem divisible (p n : ℕ) (h : p ∣ n) (hn : 0 < n) :
    p ≤ n := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => simp at hn
  | succ k => rw [Nat.mul_succ]; omega

theorem sandwich (a b x y z e : ℝ) (h1 : x ≤ y) (h2 : y ≤ z)
    (h3 : |x-a| ≤ e) (h4 : |z-b| ≤ e) (u : ℝ) (h5 : a ≤ u) (h6 : u ≤ b) :
    |y-u| ≤ e+(b-a) := by
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

theorem rankDiff (p q x y u v : ℝ) :
    (p+x)-(q+y)-(u-v)=(p-u)-(q-v)+(x-y) := by ring

theorem ratio (x y z : ℝ) (hy : 0 < y) :
    x-(x/y)*z=x/y*(y-z) := by
  field_simp

theorem transfer (D E x y : ℝ) (h : D-E=x-y) (e : ℝ)
    (hd : |D| ≤ e) (he : |E| ≤ e) : |x-y| ≤ 2*e := by
  rw [abs_le] at hd he ⊢
  constructor <;> linarith

#print axioms paired
#print axioms square
#print axioms progression
#print axioms divisible
#print axioms sandwich
#print axioms rankDiff
#print axioms ratio
#print axioms transfer

end BOC.HeightStepThin
