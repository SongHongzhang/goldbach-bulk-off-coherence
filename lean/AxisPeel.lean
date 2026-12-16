import Mathlib

namespace BOC.AxisPeel
open Finset

theorem reflect (M a b j : ℤ) :
    (M+4*(a+j))*(M+4*b)-(M+4*a)*(M+4*(b-j)) =
    8*j*(M+2*(a+b)) := by ring

theorem together (M a b j : ℤ) :
    (M+4*(a+j))*(M+4*b)+(M+4*a)*(M+4*(b-j)) =
    2*(M^2+4*M*(a+b)+16*a*b+8*j*(b-a)) := by ring

theorem oddStep {M a b : ℤ} (h : Odd M) : Odd (M+2*(a+b)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+a+b,by linarith⟩

theorem residue {u v : ℤ} {r : ℕ} (hu : Odd u) (hv : Odd v) :
    ¬ (2:ℤ)^(r+4) ∣ 8*(2^r*u)*v := by
  intro he
  obtain ⟨k,hk⟩ := he
  have h : u*v = 2*k := by
    apply mul_left_cancel₀ (show (8:ℤ)*2^r ≠ 0 by positivity)
    rw [pow_add] at hk
    linarith
  obtain ⟨l,hl⟩ := hu.mul hv
  omega

theorem spacing {a b c d s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : s ≤ c-a) (h₂ : d ≤ b) :
    s*b ≤ c*b-a*d := by
  nlinarith [mul_le_mul_of_nonneg_right h₁ hb.le,
    mul_le_mul_of_nonneg_left h₂ ha.le]

theorem distance {p q : ℝ} (hp : 0 < p) (hq : p+1 ≤ q) :
    1/q ≤ Real.log q - Real.log p := by
  have h : 0 < q := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [Real.log_div hp.ne' h.ne'] at he
  have h' : p/q + 1/q ≤ 1 := by rw [← add_div,div_le_iff₀ h]; linarith
  linarith

theorem correct {p q x t : ℝ} (h₁ : |x-p| ≤ t) (h₂ : |x-q| ≤ t)
    (h₃ : 2*t < q-p) : False := by
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem bits (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    (2*x+y)%4 = 2*x+y ∧ (2*x+y)/2 = x ∧ (2*x+y)%2 = y := by omega

theorem checksum {x y z : ℤ} (h : 4 ∣ x-y) (k : 4 ∣ y-z) :
    4 ∣ x-z := by rw [← sub_add_sub_cancel x y z]; exact dvd_add h k

#print axioms reflect
#print axioms together
#print axioms oddStep
#print axioms residue
#print axioms spacing
#print axioms distance
#print axioms correct
#print axioms bits
#print axioms checksum

end BOC.AxisPeel
