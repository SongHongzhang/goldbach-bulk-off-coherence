import Mathlib

namespace BOC.FiveScale

noncomputable def poly (B a y : ℝ) := B + (B-1)*y + a*y*(y+1)

theorem interpolate (B a : ℝ) : poly B a 0 = B ∧ poly B a (-1) = 1 := by
  unfold poly
  constructor <;> ring

theorem squared (r y : ℝ) :
    poly (r^2) ((1-r)^2) y = (r-(1-r)*y)^2 := by
  unfold poly
  ring

theorem endpoint (B L y : ℝ) (hl : 0 < L) :
    poly B (1/(L+1)-B/L) y = (1-y/L)*(B+(B-L/(L+1))*y) := by
  have h : 0 < L+1 := by linarith
  unfold poly
  field_simp
  ring

theorem valid {B L y : ℝ} (hl : 0 < L) (hy : 0 ≤ y) (hu : y ≤ L)
    (hb : (L/(L+1))^2 ≤ B) : 0 ≤ poly B (1/(L+1)-B/L) y := by
  rw [endpoint _ _ _ hl]
  have h : 0 < L+1 := by linarith
  apply mul_nonneg (sub_nonneg.mpr ((div_le_one hl).mpr hu))
  calc
    0 ≤ L*(L-y)/(L+1)^2 := by exact div_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hu)) (sq_nonneg _)
    _ = (L/(L+1))^2 + ((L/(L+1))^2-L/(L+1))*y := by field_simp; ring
    _ ≤ _ := add_le_add hb (mul_le_mul_of_nonneg_right (sub_le_sub hb le_rfl) hy)

theorem lowest {B a b x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : poly B a x = 0) (hg : 0 ≤ poly B b x) :
    poly B a y ≤ poly B b y := by
  unfold poly at *
  have hab : a ≤ b := by
    apply le_of_mul_le_mul_right _ (show 0 < x*(x+1) by positivity)
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hy)
    (by linarith))

theorem root {r L : ℝ} (hr : 0 < r) (hl : 0 < L) (h : r ≤ L/(L+1)) :
    0 < r/(1-r) ∧ r/(1-r) ≤ L ∧ poly (r^2) ((1-r)^2) (r/(1-r)) = 0 := by
  have g := (le_div_iff₀ (show 0 < L+1 by positivity)).mp h
  have u : 0 < 1-r := by nlinarith
  refine ⟨by positivity, (div_le_iff₀ u).mpr (by nlinarith), ?_⟩
  rw [squared, mul_div_cancel₀ _ u.ne', sub_self]
  norm_num

theorem threeFail {B L : ℝ} (hl : 0 < L) (hb : B < L/(L+1)) :
    poly B 0 L < 0 := by
  unfold poly
  have := (lt_div_iff₀ (show 0 < L+1 by positivity)).mp hb
  linarith

theorem modes (B a d x : ℝ) (hd : d ≠ 0) :
    poly B a ((1-x)/d) =
    (B+(B-1+a)/d+3*a/(2*d^2)) +
    (-(B-1+a)/d-2*a/d^2)*x + a/(2*d^2)*(2*x^2-1) := by
  unfold poly
  field_simp
  ring

theorem combine {z t u V R B : ℝ} (h : z+2*t+2*u = B)
    (x : ℝ) (h1 : z+2*t*x+2*u*(2*x^2-1) = 1) (d : ℝ) :
    z*(V-R) + t*((V+d-x*R)+(V-d-x*R)) +
    u*((V+2*d-(2*x^2-1)*R)+(V-2*d-(2*x^2-1)*R)) = B*V-R := by
  linear_combination V*h - R*h1

theorem entropy {S T W y : ℝ} (hy : 0 < y)
    (hm : 2*y*T ≤ y*W) (hs : W ≤ S+T) : W ≤ 2*S := by
  have : 2*T ≤ W := le_of_mul_le_mul_left (by linarith) hy
  linarith

end BOC.FiveScale

#print axioms BOC.FiveScale.interpolate
#print axioms BOC.FiveScale.squared
#print axioms BOC.FiveScale.endpoint
#print axioms BOC.FiveScale.valid
#print axioms BOC.FiveScale.lowest
#print axioms BOC.FiveScale.root
#print axioms BOC.FiveScale.threeFail
#print axioms BOC.FiveScale.modes
#print axioms BOC.FiveScale.combine
#print axioms BOC.FiveScale.entropy
