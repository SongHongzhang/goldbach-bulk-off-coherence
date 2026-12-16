import Mathlib

namespace BOC.HeightDarter

open Finset

theorem splitLoss (lam h rank μ loss : ℝ) :
    lam*h-loss = lam*rank/2+lam*(h-rank/2-μ)+(lam*μ-loss) := by ring

theorem convexGap (s : ℝ) (h : 0 < s) (h1 : s < 1) :
    0 < 1-2*s^2+s^4 := by
  have h2 : 0 < 1-s^2 := by nlinarith
  nlinarith [sq_pos_of_pos h2]

theorem net (d : ℝ) :
    d+0+(-2*d)+0+d=0 ∧ 0*d+2*(-2*d)+4*d=0 ∧
    0*d+4*(-2*d)+16*d=8*d := by
  constructor
  · ring
  · constructor <;> ring

theorem cumulative (d : ℤ) :
    d+0=d ∧ d+0+(-2*d) = -d ∧ d+0+(-2*d)+0 = -d ∧
    d+0+(-2*d)+0+d=0 := by omega

theorem thresholdCost (d t : ℤ) :
    (0 ≤ t ∧ d ≤ t ∧ -d ≤ t) ↔ |d| ≤ t := by
  rw [abs_le]
  omega

theorem matchByRanks {k l : ℕ} (a : Fin k → ℕ) (b : Fin l → ℕ)
    (ha : Monotone a) (hb : Monotone b) (hl : l ≤ k) :
    (∀ i : Fin l, a (Fin.castLE hl i) ≤ b i) ↔
    ∀ t : ℕ, (univ.filter fun j => b j ≤ t).card ≤
      (univ.filter fun j => a j ≤ t).card := by
  constructor
  · intro h t
    apply card_le_card_of_injOn (Fin.castLE hl)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (h i).trans (mem_filter.mp hi).2⟩
    · intro i _ j _ e
      exact Fin.ext (congrArg (fun x : Fin k => x.val) e)
  · intro h i
    by_contra! hx
    have h1 : (Iic i).card ≤ (univ.filter fun j => b j ≤ b i).card :=
      card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, hb (mem_Iic.mp hj)⟩
    have h2 : (univ.filter fun j => a j ≤ b i).card ≤ (Iio (Fin.castLE hl i)).card := by
      apply card_le_card
      intro j hj
      apply mem_Iio.mpr
      exact lt_of_not_ge fun ge => hx.not_ge ((ha ge).trans (mem_filter.mp hj).2)
    have h3 := h1.trans ((h (b i)).trans h2)
    simp at h3

theorem oriented (d t : ℤ) (ht : |d| ≤ t) :
    (0 ≤ d ∧ 0 ≤ -d+t ∧ 0 ≤ t) ↔ 0 ≤ d := by
  rw [abs_le] at ht
  omega

theorem catalyst (x y c : ℝ) (hc : 0 < c) (h : x*c=y*c) : x=y :=
  mul_right_cancel₀ hc.ne' h

#print axioms splitLoss
#print axioms convexGap
#print axioms net
#print axioms cumulative
#print axioms thresholdCost
#print axioms matchByRanks
#print axioms oriented
#print axioms catalyst

end BOC.HeightDarter
