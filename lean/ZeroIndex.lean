import Mathlib

namespace BOC.ZeroIndex
open Finset

variable {q : ℕ} [NeZero q]

theorem project (a x : ZMod q) (ha : a ^ 2 = 1) :
    2 * (∑ χ : DirichletCharacter ℂ q with χ a = -1, χ x) =
    (if x = 1 then (q.totient : ℂ) else 0) -
    (if x = a then (q.totient : ℂ) else 0) := by
  have he : a*x = 1 ↔ x = a := by
    constructor
    · intro h
      have := congrArg (a * ·) h
      rwa [← mul_assoc, ← pow_two, ha, one_mul, mul_one] at this
    · rintro rfl
      rwa [← pow_two]
  simp only [← he]
  rw [← DirichletCharacter.sum_characters_eq ℂ x,
      ← DirichletCharacter.sum_characters_eq ℂ (a*x), ← sum_sub_distrib,
      sum_filter, mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  have hc : χ a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  rw [map_mul]
  rcases sq_eq_one_iff.mp hc with h|h
  · simp [h, show (1 : ℂ) ≠ -1 by norm_num]
  · rw [ite_eq_left h, h]
    ring

theorem count (a : ZMod q) (ha : a ^ 2 = 1) (h : a ≠ 1) :
    2 * ((univ.filter (fun χ : DirichletCharacter ℂ q => χ a = -1)).card : ℂ)
      = q.totient := by
  simpa [Ne.symm h] using project a 1 ha

theorem balanced (a : ZMod q) (ha : a ^ 2 = 1) (h : a ≠ -1) (ht : (-1 : ZMod q) ≠ 1) :
    (∑ χ : DirichletCharacter ℂ q with χ a = -1, χ (-1)) = 0 := by
  have g := project a (-1) ha
  simpa [Ne.symm h, ht] using g

theorem totientSum (p : ℝ) (r : ℕ) :
    1 + (∑ j ∈ range r, p^j*(p-1)) = p^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

theorem conductorRatio (p : ℝ) (r : ℕ) (hp : 1 < p) :
    (1 + (∑ j ∈ range r, p^j*(p-1))) / (p^r*(p-1)) = 1 / (p-1) := by
  have h : p ≠ 0 := by linarith
  have g : p - 1 ≠ 0 := by linarith
  rw [totientSum]
  field_simp

theorem smallDivisor {v d : ℤ} (h : d ∣ 2*v) (g : d ∣ v-2) : d ∣ 4 := by
  convert dvd_sub h (dvd_mul_of_dvd_right g 2) using 1
  ring

theorem firstHit {v d m : ℤ} (h : d ∣ 2*v) (g : d ∣ m-(v-1)) (hm : 2 ≤ m) :
    d ≤ 3*m := by
  have hd : d ∣ 2*(m+1) := by
    convert dvd_add h (dvd_mul_of_dvd_right g 2) using 1
    ring
  have := Int.le_of_dvd (by omega : 0 < 2*(m+1)) hd
  omega

theorem separate {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ s, z i) * star (∑ i ∈ s, z i) =
    (∑ i ∈ s, z i * star (z i)) + ∑ i ∈ s, ∑ j ∈ s.erase i, z i * star (z j) := by
  rw [star_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  exact (add_sum_erase s (fun j => z i * star (z j)) hi).symm

theorem direction {J E A C B I x y b d e : ℝ}
    (h : J = A-E-b+d) (hc : E = C-I*x+e) (ha : A = B-I*y+e) :
    J = B-C+I*(x-y)-b+d := by linarith

end BOC.ZeroIndex

#print axioms BOC.ZeroIndex.project
#print axioms BOC.ZeroIndex.count
#print axioms BOC.ZeroIndex.balanced
#print axioms BOC.ZeroIndex.totientSum
#print axioms BOC.ZeroIndex.conductorRatio
#print axioms BOC.ZeroIndex.smallDivisor
#print axioms BOC.ZeroIndex.firstHit
#print axioms BOC.ZeroIndex.separate
#print axioms BOC.ZeroIndex.direction
