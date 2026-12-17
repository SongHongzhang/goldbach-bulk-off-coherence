import Mathlib

namespace BOC.HeightIslandJay

theorem hit {F : Type} [Field F] (w d s : F) (hw : w ≠ 0) :
    s*w+d=0 ↔ s = -d/w := by rw [eq_div_iff hw]; constructor <;> intro h <;> linear_combination h

theorem noHit {F : Type} [Field F] (s d : F) (hd : d ≠ 0) :
    s * 0 + d ≠ 0 := by simpa using hd

theorem repeated (a b : ℕ) : (1:ℤ)-b+a-1 = (a:ℤ)-b := by ring

theorem minimal (n k : ℕ) (h : n ≥ k) (g : n ≠ k) : k+1 ≤ n := by omega

theorem twice (a : ℤ) (h : a=1 ∨ a= -1) :
    2 * (if a=1 then (1:ℤ) else 0) - 1 = a := by
  rcases h with rfl | rfl <;> norm_num

theorem balanced (t : ℝ) :
    2*t - (1+t^2) = -(1-t)^2 := by ring

theorem logBounds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b-a)/a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have k := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div hb.ne' ha.ne'] at h
  rw [Real.log_div ha.ne' hb.ne'] at k
  rw [sub_div, div_self hb.ne', sub_div, div_self ha.ne']
  constructor <;> linarith

#print axioms hit
#print axioms noHit
#print axioms repeated
#print axioms minimal
#print axioms twice
#print axioms balanced
#print axioms logBounds

end BOC.HeightIslandJay
