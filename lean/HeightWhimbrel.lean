import Mathlib
namespace BOC.HeightWhimbrel
open Finset

theorem hit {p x y : ℕ} (h : p ∣ x) : p ∣ x+y ↔ p ∣ y :=
  (Nat.dvd_add_iff_right h).symm

theorem noExtra {p x : ℕ} (h : ¬p^2 ∣ p*x) : ¬p ∣ x := by
  intro g
  exact h (by rw [pow_two]; exact Nat.mul_dvd_mul_left p g)

theorem placements (a b c d : Bool) (u : (a || b) = true) (v : (c || d) = true) :
    (((a && b) && (c && d)) ||
    ((a && b) && (xor c d)) ||
    ((xor a b) && (c && d)) ||
    ((xor a b) && (xor c d))) = true := by
  decide +revert

theorem single {p q x y t : ℕ} (hp : 0 < p) :
    p*q*x+p*y=p*t ↔ q*x+y=t := by
  rw [mul_assoc, ← mul_add, Nat.mul_right_inj (ne_of_gt hp)]

theorem doubleHit {p q x y t : ℕ} (hp : 0 < p) (hq : 0 < q) :
    p*q*x+p*q*y=p*q*t ↔ x+y=t := by
  rw [← mul_add, Nat.mul_right_inj (ne_of_gt (Nat.mul_pos hp hq))]

theorem changed {p B n s m : ℕ} (h : m+s=n) (hb : B ∣ s)
    (hm : p ∣ m) (hn : ¬p ∣ n) : ¬p ∣ B := by
  intro g
  apply hn
  rw [← h]
  exact dvd_add hm (dvd_trans g hb)

theorem squareLoss (p q R : ℝ) (hr : 0 < R) (hp : R ≤ p) (hq : R ≤ q) :
    1/(p^2*q)+1/(p*q^2) ≤ 2/R^3 := by
  have a : 0 < p := by linarith
  have b : 0 < q := by linarith
  have g : R^3 ≤ p^2*q := by rw [pow_succ]; gcongr
  have f : R^3 ≤ p*q^2 := by rw [pow_succ']; gcongr
  rw [show (2:ℝ)/R^3 = 1/R^3+1/R^3 by ring]
  exact add_le_add (one_div_le_one_div_of_le (by positivity) g)
    (one_div_le_one_div_of_le (by positivity) f)

theorem budget (u v w e : ℝ) (hu : |u-v| ≤ e) (hw : |w| ≤ 1) :
    |w*u-w*v| ≤ e := by
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans hu

#print axioms hit
#print axioms noExtra
#print axioms placements
#print axioms single
#print axioms doubleHit
#print axioms changed
#print axioms squareLoss
#print axioms budget
end BOC.HeightWhimbrel
