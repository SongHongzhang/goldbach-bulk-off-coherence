import Mathlib
namespace BOC.HeightMalkoha

theorem blocks (m n f : ℝ) (hf : 0 < f) :
    ((m+f^2)*(n+f^2))/f^2=m*n/f^2 + m+n+f^2 := by
  field_simp
  ring

theorem sieve (m n f : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hf : 0 < f) :
    Real.sqrt ((m+f^2)*(n+f^2))/f ≤
      Real.sqrt (m*n)/f+Real.sqrt m+Real.sqrt n+f := by
  have t : 0 ≤ Real.sqrt (m*n)/f := by positivity
  have r : 0 ≤ Real.sqrt m := by positivity
  have s : 0 ≤ Real.sqrt n := by positivity
  have B (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2+b^2 ≤ (a+b)^2 := by nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (by positivity), blocks m n f hf]
  have v : (Real.sqrt (m*n)/f)^2 = m*n/f^2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (Real.sqrt (m*n)/f+Real.sqrt m)^2+n+f^2 := by
      have := B _ _ t r
      rw [v,Real.sq_sqrt hm] at this
      linarith
    _ ≤ (Real.sqrt (m*n)/f+Real.sqrt m+Real.sqrt n)^2+f^2 := by
      have := B _ _ (add_nonneg t r) s
      rw [Real.sq_sqrt hn] at this
      linarith
    _ ≤ _ := B _ _ (by positivity) hf.le

theorem noSmall {q e x v : ℕ} (h : x ≡ v [MOD q]) (k : e ∣ x)
    (a : v.Coprime q) : e.Coprime q := by
  apply Nat.Coprime.of_dvd_left k
  exact h.gcd_eq.trans a

theorem budget (a b c d : ℝ) (h : a ≤ b*c) (k : c*d ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) : a*d ≤ b := by
  calc
    _ ≤ (b*c)*d := mul_le_mul_of_nonneg_right h hd
    _ ≤ b := by rw [mul_assoc]; exact mul_le_of_le_one_right hb k

theorem cutoff {d p q r : ℕ} (h : d*p ≤ q) (k : r ≤ p) : d*r ≤ q :=
  (Nat.mul_le_mul_left d k).trans h

theorem total (n a b c d : ℝ) :
    n-a+b-c-d = n+(b-(a+c))-d := by ring

#print axioms blocks
#print axioms sieve
#print axioms noSmall
#print axioms budget
#print axioms cutoff
#print axioms total
end BOC.HeightMalkoha
