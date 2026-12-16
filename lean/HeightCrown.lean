import Mathlib

namespace BOC.HeightCrown

theorem divide {a b k : ℕ} (ha : Odd a)
    (h : 2 * 2^k ∣ 2 * (a*b)) : 2^k ∣ b := by
  have e := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have c : Nat.Coprime (2^k) a := (Nat.coprime_two_left.mpr ha).pow_left k
  exact c.dvd_of_dvd_mul_left e

theorem roots {y k : ℕ} (hy : 1 ≤ y) (ho : Odd y)
    (h : 2 * 2^k ∣ y^2-1) : 2^k ∣ y-1 ∨ 2^k ∣ y+1 := by
  have h1 : (y-1)*(y+1) = y^2-1 := by
    rw [Nat.sub_mul, one_mul]; simp only [mul_add, mul_one, sq]; omega
  rw [← h1] at h
  obtain ⟨i,hi⟩ := ho
  rcases Nat.even_or_odd i with ⟨j,hj⟩|⟨j,hj⟩
  · left
    have hj' : y+1 = 2*(2*j+1) := by omega
    rw [hj', mul_comm (y-1), mul_assoc] at h
    exact divide ⟨j,rfl⟩ h
  · right
    have hj' : y-1 = 2*(2*j+1) := by omega
    rw [hj', mul_assoc] at h
    exact divide ⟨j,rfl⟩ h

theorem ratio {F : Type*} [Field F] (x t : F) (k : ℕ) (ht : t ≠ 0)
    (h : (t+x)^k+t^k=0) : (1+x/t)^k = -1 := by
  rw [← div_self ht, ← add_div, div_pow, div_eq_iff (pow_ne_zero _ ht)]
  rw [div_self ht]
  linear_combination h

theorem order {F : Type*} [Field F] (z : F) (k : ℕ)
    (h : z^k = -1) : z^(k*2) = 1 := by rw [pow_mul,h]; ring

theorem avoid {F : Type*} [Field F] (z : F) (k m : ℕ)
    (h : z^k = -1) (hn : (-1:F) ≠ 1) (hm : m ∣ k) : z^m ≠ 1 := by
  obtain ⟨a,rfl⟩ := hm
  intro e
  rw [pow_mul,e,one_pow] at h
  exact hn h.symm

theorem realLog (v : ℝ) (h : |v| ≤ 1/2) :
    |Real.log (1+v)-v| ≤ 2*v^2 := by
  have hp : 0 < 1+v := by linarith [neg_le_abs v]
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at l
  rw [abs_le]
  constructor
  · have c : (1+v)⁻¹ ≤ 1-v+2*v^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1+2*v by linarith [neg_le_abs v])]
    linarith
  · nlinarith [Real.log_le_sub_one_of_pos hp]

theorem flip (a : ℝ) :
    Real.log (1+Real.exp a)-Real.log (1+Real.exp (-a))=a := by
  rw [sub_eq_iff_eq_add, ← Real.log_exp a, ← Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_exp, Real.exp_neg]
  congr 1
  field_simp
  ring

theorem squeeze (a b : ℝ) (h : -b ≤ a) :
    Real.log (1+Real.exp a)-Real.log (1+Real.exp b) ≤ a := by
  have h' : Real.log (1+Real.exp (-a)) ≤ Real.log (1+Real.exp b) :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  linarith [flip a]

theorem sandwich (a b : ℝ) (h : a+b ≤ 0) :
    a ≤ Real.log (1+Real.exp a)-Real.log (1+Real.exp b) ∧
    Real.log (1+Real.exp a)-Real.log (1+Real.exp b) ≤ -b := by
  have h₁ : Real.log (1+Real.exp b) ≤ Real.log (1+Real.exp (-a)) :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have h₂ : Real.log (1+Real.exp a) ≤ Real.log (1+Real.exp (-b)) :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  constructor <;> linarith [flip a, flip b]

theorem small (x : ℝ) (h : |x| ≤ 1/6000) (t : ℝ) (ht : t ≤ -1/3000) : t+x < 0 := by
  linarith [le_abs_self x]

#print axioms divide
#print axioms roots
#print axioms ratio
#print axioms order
#print axioms avoid
#print axioms realLog
#print axioms flip
#print axioms squeeze
#print axioms sandwich
#print axioms small

end BOC.HeightCrown
