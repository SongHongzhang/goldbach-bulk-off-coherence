import Mathlib
namespace BOC.HeightPiculet
open Finset

theorem removal (l m L A C : ℝ) (hk : 1 ≤ l+m) :
    A+C+max (l+m-1) 0*L-(A+l*L) = C+(m-1)*L := by
  rw [max_eq_left (by linarith : 0 ≤ l+m-1)]
  ring

theorem sumLeaves (s t : Finset ℕ) (E : ℕ → ℕ → Prop)
    [DecidableRel E] (f : ℕ → ℝ) :
    (∑ q ∈ s, ∑ p ∈ t with E q p, (f p+f q)) -
      (∑ q ∈ s, ∑ p ∈ t with E q p, f p) =
      ∑ q ∈ s, ((t.filter (E q)).card:ℝ)*f q := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp [sum_add_distrib]

theorem clique (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ s, ∑ _q ∈ s.erase p, f p) =
      ((s.card:ℝ)-1)*∑ p ∈ s, f p := by
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  simp only [sum_const, nsmul_eq_mul, card_erase_of_mem hp]
  rw [Nat.cast_sub (card_pos.mpr ⟨p,hp⟩),Nat.cast_one]

theorem excess (n Q x y a : ℕ) (hx : Q < x) (hy : Q < y) (h : a*x*y ≤ n) :
    a*Q^2 ≤ n := by
  rw [sq, ← mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx.le) hy.le).trans h

theorem triangle (a b c : ℝ) :
    (a+b)+(a+c)+(b+c)-(b+c)=2*a+(b+c) := by ring

theorem bounds (m Y U V C L : ℝ) (hm : 1 ≤ m)
    (hv : 0 ≤ V) (hl : 0 ≤ L) (hc : 0 ≤ C) (h : C ≤ m*U)
    (e : U+V+L ≤ Y) :
    0 ≤ C+(m-1)*(V+L) ∧ C+(m-1)*(V+L) ≤ m*Y := by
  have r : 0 ≤ m-1 := by linarith
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ m)]

theorem fixedRow (y q t : ℕ) (h : q ∣ y) :
    t ∣ y/q ↔ q*t ∣ y := by
  rw [Nat.dvd_div_iff_mul_dvd h, mul_comm]

theorem triangleSupport {a b c x y : ℕ}
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (hab : x = a ∨ x = b ∨ y = a ∨ y = b)
    (hac : x = a ∨ x = c ∨ y = a ∨ y = c)
    (hbc : x = b ∨ x = c ∨ y = b ∨ y = c) :
    (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) := by
  grind

#print axioms removal
#print axioms sumLeaves
#print axioms clique
#print axioms excess
#print axioms triangle
#print axioms bounds
#print axioms fixedRow
#print axioms triangleSupport
end BOC.HeightPiculet
