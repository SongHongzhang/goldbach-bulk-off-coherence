import Mathlib

namespace BOC.HeightPetrel

open Finset

theorem exponents (b c d : ℤ) (hb : 2 ≤ b)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    |1-d+(b-1)*c| = (1-c)*(1-d)+c*(b-d) ∧
    |1-d-b*c| = (1-c)*(1-d)+c*(b-1+d) ∧
    |c-d| = c+d-2*c*d := by
  have abs_eq_ite (a : ℤ) : |a| = if 0 ≤ a then a else -a := by
    split
    · exact abs_of_nonneg (by assumption)
    · exact abs_of_neg (by omega)
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [abs_eq_ite, mul_zero, mul_one, zero_mul, one_mul] <;> split_ifs <;> omega

theorem limits (b c d : ℤ) (hb : 2 ≤ b)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    |1-d+(b-1)*c| ≤ b ∧ |1-d-b*c| ≤ b ∧ |c-d| ≤ b := by
  obtain ⟨h, i, j⟩ := exponents b c d hb hc hd
  rw [h,i,j]
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [mul_zero, mul_one, zero_mul, one_mul] <;> omega

theorem cell (G : ℤ → ℝ) (hz : G 0 = 0) (b c d : ℤ) (hb : 2 ≤ b)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    G |1-d+(b-1)*c| + G |1-d-b*c| + G |c-d| - 2*G 1 =
    (G b+G (b-1)-G 1)*c - G 1*d := by
  obtain ⟨h, i, j⟩ := exponents b c d hb hc hd
  rw [h,i,j]
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp [hz] <;> ring

theorem firstTwo (A L g B c r z : ℝ) :
    B*(A-g)*c-g*r+(g-A+L)*z + (B*(L-g)*c-g*r+(g+A-L)*z) =
    B*(A+L-2*g)*c-2*g*(r-z) := by ring

theorem contrast (A L g B c r z : ℝ) :
    B*(A-g)*c-g*r+(g-A+L)*z - (B*(L-g)*c-g*r+(g+A-L)*z) =
    (A-L)*(B*c-2*z) := by ring

theorem third (A L g B c r z : ℝ) :
    B*(A+L-2*g)*c-2*g*(r-z) + g*(B*c+r-2*z) =
    B*(A+L-g)*c-g*r := by ring

theorem total {ι : Type*} (u : Finset ι) (c d : ι → ℝ) (A L g : ℝ) :
    ∑ i ∈ u, ((A+L-g)*c i - g*d i) =
    (A+L-g)*(∑ i ∈ u, c i) - g*(∑ i ∈ u, d i) := by
  rw [sum_sub_distrib, mul_sum, mul_sum]

theorem calibrate (A L g B c r N : ℝ) (hg : 0 < g) (hn : 0 < N)
    (h : B*(A+L-g) = N*g) :
    (B*(A+L-g)*c-g*r)/(N*g) = c-r/N := by
  rw [h]
  field_simp

theorem ratio (s x : ℝ) (hs : 4 ≤ s) (hx : 1 < x) :
    s*(x+x⁻¹-2) < s*x+(s*x)⁻¹-2 := by
  have h : 0 < s := by linarith
  have h' : 0 < x := by linarith
  field_simp
  nlinarith [mul_pos (show 0 < s*(s-1) by nlinarith) (sub_pos.mpr hx),
    sq_nonneg (s-1)]

theorem margin (w z j m : ℝ) (ha : w-z ≤ 1/4608)
    (hb : z-m-j ≤ 1/4608) (hc : m-1/2304 ≤ w) :
    -(1/1152) ≤ j := by linarith

theorem extra (k : ℕ) :
    (if k = 0 then 0 else 1) + (k-1) = k := by
  split <;> omega

theorem capacity {ι : Type*} (u : Finset ι) (k : ι → ℕ) (M : ℕ)
    (h : ∑ i ∈ u, k i ≤ M) :
    ∑ i ∈ u, (1+(k i-1)) ≤ u.card+M := by
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  exact Nat.add_le_add_left (le_trans (sum_le_sum fun i _ => Nat.sub_le (k i) 1) h) _

#print axioms exponents
#print axioms limits
#print axioms cell
#print axioms firstTwo
#print axioms contrast
#print axioms third
#print axioms total
#print axioms calibrate
#print axioms ratio
#print axioms margin
#print axioms extra
#print axioms capacity

end BOC.HeightPetrel
