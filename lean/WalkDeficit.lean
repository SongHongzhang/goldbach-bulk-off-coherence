import Mathlib

namespace BOC.WalkDeficit

theorem iterate {a : ℕ → ℝ} {c : ℝ} (r : ℕ) (h : ∀ j < r, a j ≤ c + a (j+1)) :
    a 0 ≤ r*c + a r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := h r (by omega)
    rw [Nat.cast_succ]
    linarith

theorem loss {D B S x : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hp : (1-x)*S ≤ B) :
    D - B - D*x ≤ max (D-S) 0 := by
  by_cases h : S ≤ D
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_right h hx]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    by_cases hd : 1 ≤ x
    · nlinarith [mul_le_mul_of_nonneg_left hd hD]
    · nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h)
        (sub_nonneg.mpr (le_of_not_ge hd))]

noncomputable def a : ℝ := 22263/100000
noncomputable def b : ℝ := 3543/1000000
noncomputable def cost : ℝ := 1/1152 + 1/100000

noncomputable def fixed (B : ℝ) : ℝ := (a*B + 4*cost) / (a-b)

theorem base {B : ℝ} (hb : 131/100 ≤ B) : B ≤ fixed B := by
  unfold fixed a b cost
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 22263/100000 - 3543/1000000)]
  linarith

theorem contract {B x y : ℝ} (hx : 0 ≤ x)
    (h : y ≤ 4*cost + (1-a+b)*(fixed B + x) + a*B) :
    y ≤ fixed B + (4/5)*x := by
  unfold fixed a b cost at *
  norm_num at *
  linarith

theorem margin {B : ℝ} (hb : 131/100 ≤ B) :
    1/5000 < B*(36/35) - (fixed B + 7*(4/5)^65) := by
  unfold fixed a b cost
  norm_num
  linarith

end BOC.WalkDeficit

#print axioms BOC.WalkDeficit.iterate
#print axioms BOC.WalkDeficit.loss
#print axioms BOC.WalkDeficit.base
#print axioms BOC.WalkDeficit.contract
#print axioms BOC.WalkDeficit.margin
