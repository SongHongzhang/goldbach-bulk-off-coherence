import Mathlib

namespace BOC.HeightMulti

theorem twins (p q r s t : ℤ) :
    p*(r+q*t)+q*(s-p*t) = p*r+q*s := by ring

theorem partners (p q s t w : ℤ) :
    w-q*(s-p*t) = w-q*s+p*q*t := by ring

theorem twoAvoid (ℓ : ℝ) :
    (ℓ-2)*(ℓ-3) = (ℓ-1)*(ℓ-4)+2 := by ring

theorem localBound (p j : ℝ) (hp : 0 < p) (h : 0 ≤ j) (hm : j ≤ p) :
    (1-j/p)*(1-(j+1)/p) ≤ (1-j/p)^2*(1-1/p) := by
  field_simp
  nlinarith [mul_nonneg h (sub_nonneg.mpr hm)]

theorem bernoulli (p : ℝ) (hp : 1 ≤ p) (j : ℕ) :
    1-(j:ℝ)/p ≤ (1-1/p)^j := by
  have h : (-1:ℝ) ≤ -(1/p) := by
    rw [neg_le_neg_iff]
    exact (div_le_self (by norm_num) hp)
  have e := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/p) by linarith) j
  rw [sub_eq_add_neg (1:ℝ) (1/p)]
  convert e using 1
  ring

theorem collision (m j c : ℕ) (hj : j ≤ m) (hc : m-j ≤ c) :
    2*m+1 ≤ (2*j+1)+2*c ∧ m+1 ≤ j+1+2*c := by omega

theorem meanLocal (u : ℝ) (h : u ≤ 1/2) (m : ℕ) :
    (1-u)*(1-2*u)^m ≤ (1-u)^(2*m+1) := by
  rw [pow_succ', pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact pow_le_pow_left₀ (by linarith) (by nlinarith [sq_nonneg u]) _

theorem rescale (n H p Q M : ℝ) (hn : 0 < n) (hp : 0 < p) (hq : 0 < Q)
    (hm : M = n/(p*Q)) (k : ℕ) :
    Q^k * (H^2/n)^(k+1) * (n/p) * M^k = (H^2/p)^(k+1) := by
  rw [hm, pow_succ, pow_succ]
  simp only [div_pow, mul_pow]
  field_simp
  rw [pow_succ, pow_succ]
  ring

theorem repeated (a M : ℝ) (ha : 0 < a) (hm : 1 ≤ M) (j k : ℕ) (h : j ≤ k) :
    a^j * M^j * a^(k-j) ≤ M^k * a^k := by
  rw [show a^j * M^j * a^(k-j) = M^j * a^k by
        rw [mul_comm (a^j), mul_assoc, ← pow_add, Nat.add_sub_of_le h]]
  gcongr

theorem clipping (x l : ℝ) (hl : 0 < l) (k : ℕ) :
    |x - max (-l) (min l x)| * l^k ≤ |x|^(k+1) := by
  rw [pow_succ']
  by_cases h : |x| ≤ l
  · rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1,
        sub_self, abs_zero, zero_mul]
    positivity
  have t := le_of_not_ge h
  have ha : |x - max (-l) (min l x)| ≤ |x| := by
    rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx] at t
      rw [min_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos hx]
      linarith
    rw [abs_of_nonneg hx] at t
    rw [min_eq_left (by linarith), max_eq_right (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg hx]
    linarith
  gcongr

#print axioms twins
#print axioms partners
#print axioms twoAvoid
#print axioms localBound
#print axioms bernoulli
#print axioms collision
#print axioms meanLocal
#print axioms rescale
#print axioms repeated
#print axioms clipping

end BOC.HeightMulti
