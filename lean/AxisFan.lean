import Mathlib

namespace BOC.AxisFan
open Finset

theorem diminish (w a b c : ℕ) (h : a ≤ b) :
    min w (b+c) - min w b ≤ min w (a+c) - min w a := by omega

theorem merge (w a b c : ℕ) :
    min w (a+b+c) + min w a ≤ min w (a+b) + min w (a+c) := by omega

theorem unionMin {s a b c d : ℝ}
    (hu : a + b ≤ c + d) (hc : c = s) (hd : d = s)
    (hb : s ≤ b) (ha : s ≤ a) : a = s := by linarith

theorem rise {x y a b r : ℝ} (hx : a = r*x) (hy : r*(x+y) < a+b) :
    r*y < b := by linarith

theorem chainScale {a b x y z : ℝ} (hb : 0 ≤ b)
    (hx : a*x ≤ y) (hy : b*y ≤ z) : a*b*x ≤ z := by
  nlinarith [mul_le_mul_of_nonneg_left hx hb]

theorem slices {a b c d : ℕ} (h : a*b ≤ c*d) (u : ℕ) :
    a*(u*b) ≤ (c*u)*d := by
  simpa only [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left u h

theorem balance {A B Z x y t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hxy : x ≤ y) (ha : A ≤ Z + (1-t)*x) (hb : B ≤ Z - t*y) :
    t*A + (1-t)*B ≤ Z := by
  have hs := mul_le_mul_of_nonneg_left hxy (mul_nonneg ht (sub_nonneg.mpr ht'))
  nlinarith [mul_le_mul_of_nonneg_left ha ht,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht')]

theorem diagonal {n : ℕ}
    (f g : Fin n → ℕ) (h : ∀ i, f i ≤ g i)
    (hs : ∑ i, f i = ∑ i, g i) : f = g := by
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (s := univ) (fun j _ => h j)).mp hs i (mem_univ i)

theorem dominant {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (h : S.Nonempty) :
    ∃ i ∈ S, ∑ j ∈ S, p j ≤ S.card * p i := by
  obtain ⟨i, hi, hm⟩ := S.exists_max_image p h
  refine ⟨i, hi, ?_⟩
  simpa using Finset.sum_le_sum (s := S) (fun j hj => hm j hj)

theorem strictLoss {x y a b : ℝ} (h : a*b ≠ 0) (hk : x ≠ y) :
    0 < (a*b)^2 * (x-y)^2 :=
  mul_pos (sq_pos_of_ne_zero h) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))

#print axioms diminish
#print axioms merge
#print axioms unionMin
#print axioms rise
#print axioms chainScale
#print axioms slices
#print axioms balance
#print axioms diagonal
#print axioms dominant
#print axioms strictLoss

end BOC.AxisFan
