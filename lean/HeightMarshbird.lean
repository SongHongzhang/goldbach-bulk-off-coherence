import Mathlib

namespace BOC.HeightMarshbird

theorem once (k : ℕ) : k ≤ 1 + k.choose 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega

theorem triple (k : ℕ) : k ≤ 3 + k.choose 4 := by
  induction k with
  | zero => simp
  | succ n ih =>
    by_cases h : n < 3
    · omega
    · rw [Nat.choose_succ_succ]
      change n+1 ≤ 3+(n.choose 3+n.choose 4)
      have := Nat.choose_pos (show 3 ≤ n by omega)
      omega

theorem pay (w h c x : ℝ) (hw : 0 ≤ w) (hh : w ≤ h) (hc : 0 ≤ c)
    (f : x ≤ 3+c) :
    w*x ≤ 3*w+h*c := by
  nlinarith [mul_nonneg hw (sub_nonneg.mpr f),mul_nonneg hc (sub_nonneg.mpr hh)]

theorem signed (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max (x-y) 0 ≤ x ∧ max (y-x) 0 ≤ y := by
  exact ⟨max_le (by linarith) hx, max_le (by linarith) hy⟩

theorem mixed : (2:ℚ)+4/13-1-4/3 = -1/39 := by norm_num

theorem deep : (2:ℚ)+2/3-3 = -1/3 := by norm_num

theorem average (k m a b : ℝ) (hk : 0 < k) (hm : 0 < m)
    (h : k*a ≤ m*b) : a/m ≤ b/k := (div_le_div_iff₀ hm hk).mpr (by nlinarith)

theorem center (a b x y : ℝ) (ha : |a| ≤ x) (hb : |b| ≤ y) :
    |a-b| ≤ x+y := (abs_sub a b).trans (add_le_add ha hb)

#print axioms once
#print axioms triple
#print axioms pay
#print axioms signed
#print axioms mixed
#print axioms deep
#print axioms average
#print axioms center

end BOC.HeightMarshbird
