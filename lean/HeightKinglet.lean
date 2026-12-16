import Mathlib

namespace BOC.HeightKinglet

open Finset

theorem step (p r c : ℂ) (h : (r-1)^2*p=c*r) (j : ℕ) :
    p*r^(j+2)-2*(p*r^(j+1))+p*r^j=c*r^(j+1) := by
  linear_combination r^j * h

theorem harmonic {ι : Type*} [Fintype ι] (p r : ι → ℂ) (c : ℂ)
    (h : ∀ i, (r i-1)^2*p i=c*r i) (j : ℕ) (hz : ∑ i, r i^(j+1)=0) :
    (∑ i, p i*r i^(j+2))-2*(∑ i, p i*r i^(j+1))+(∑ i, p i*r i^j)=0 := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  simp_rw [step _ _ c (h _) j]
  rw [← mul_sum, hz, mul_zero]

theorem line (f : ℕ → ℂ) (N : ℕ)
    (h : ∀ j, j+2 ≤ N → f (j+2)-2*f (j+1)+f j=0)
    (j : ℕ) (hj : j ≤ N) : f j=f 0+j*(f 1-f 0) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp
    | 1 => push_cast; ring
    | k+2 =>
      have a := ih k (by omega) (by omega)
      have b := ih (k+1) (by omega) (by omega)
      have d := h k hj
      rw [a, b] at d
      push_cast at d ⊢
      linear_combination d

theorem interpolate (f : ℕ → ℂ) (N : ℕ)
    (h : ∀ j, j+2 ≤ N → f (j+2)-2*f (j+1)+f j=0)
    (j : ℕ) (hj : j ≤ N) :
    N*f j=((N:ℂ)-j)*f 0+j*f N := by
  rw [line f N h j hj, line f N h N le_rfl]
  ring

theorem fold (p q : ℕ) (N : ℕ) (hp : p ≤ N) (hq : q ≤ N)
    (h : p=0 ∨ q=0) : (p : ℤ)-q ≤ N ∧ -(N:ℤ) ≤ (p:ℤ)-q ∧ p+q ≤ N := by omega

theorem difference (N U V d y t : ℚ)
    (h : N*y=N*d-7/4*(U+V)) (k : 4*N*t=U-V) :
    U=N*(2*(d-y)/7+2*t) ∧ V=N*(2*(d-y)/7-2*t) := by
  constructor <;> linarith

theorem minors (a b c t : ℚ) (h : a=c+t) (k : b=c-t) :
    a^2-b^2=4*c*t := by rw [h,k]; ring

#print axioms step
#print axioms harmonic
#print axioms line
#print axioms interpolate
#print axioms fold
#print axioms difference
#print axioms minors

end BOC.HeightKinglet
