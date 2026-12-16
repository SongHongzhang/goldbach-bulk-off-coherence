import Mathlib

namespace BOC.HeightSample

theorem conflict {p x y a b : ℤ} (hx : p ∣ x-a) (hy : p ∣ y-b) :
    p ∣ (x-y)-(a-b) := by
  convert dvd_sub hx hy using 1
  ring

theorem unique {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → κ → ZMod 2) (p : ι → κ)
    (h : ∀ i j, v i (p j) = if i = j then 1 else 0)
    (c : ι → ZMod 2) (hz : ∀ y, ∑ i, c i * v i y = 0) :
    ∀ i, c i = 0 := by
  intro j
  simpa [h] using hz (p j)

theorem compress {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n F) (R : Matrix n m F) (h : A*R=1)
    (B : Matrix m m F) : A * (R*B) = B := by
  rw [← Matrix.mul_assoc, h, one_mul]

theorem translate {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n]
    (A : Matrix m n F) (U V : Matrix n m F)
    (X Y : Matrix m m F) (hu : A*U = X) (hv : A*V = Y-X) :
    A*(U+V) = Y := by rw [Matrix.mul_add, hu, hv, add_sub_cancel]

theorem logBound (x : ℝ) (hu : x ≤ 1/2) :
    |Real.log (1-x)+x| ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h2
  have h3 : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x]

theorem orientation (j a b p q x y e : ℝ)
    (hc : |x+b*p| ≤ e) (hs : |y+b*q| ≤ e)
    (hj : |j-(b*(p-q)-a)| ≤ e) :
    |j-(y-x-a)| ≤ 3*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem enough (j a x y : ℝ)
    (h : |j-(y-x-a)| ≤ 1/2304) (g : x ≤ y-a+1/2304) :
    -1/1152 ≤ j := by linarith [(abs_le.mp h).1]

#print axioms conflict
#print axioms unique
#print axioms compress
#print axioms translate
#print axioms logBound
#print axioms orientation
#print axioms enough
end BOC.HeightSample
