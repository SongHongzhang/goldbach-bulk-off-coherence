import Mathlib

namespace BOC.HeightTint

open Finset

theorem flip (u v x y : ℝ) :
    ((u+x)*(v-y)+(u-x)*(v+y))/2 = u*v-x*y := by ring

theorem same (u v x y : ℝ) :
    ((u+x)*(v+y)+(u-x)*(v-y))/2 = u*v+x*y := by ring

theorem encode (u p q : ℝ) : 2*(u+p)-(u+p+q)=u+(p-q) := by ring

theorem divide (x y z w : ℝ) (e : ℝ) (he : 0 ≤ e)
    (h : x-y=z+w+e) : z+w ≤ x-y := by linarith

theorem absolute (x y a : ℝ) (ha : 0 ≤ a) :
    |a*x*y| ≤ a*(x^2+y^2)/2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  nlinarith [mul_nonneg ha (sq_nonneg (|x|-|y|)),
    congrArg (fun z : ℝ => a*z) (sq_abs x), congrArg (fun z : ℝ => a*z) (sq_abs y)]

theorem row {ι : Type*} [Fintype ι] (D : ι → ι → ℝ) (x : ι → ℝ) (b : ℝ)
    (hs : ∀ i j, D i j = D j i)
    (h : ∀ i, ∑ j, D i j ≤ b) :
    ∑ i, ∑ j, D i j*((x i)^2 + (x j)^2) ≤ 2*b*(∑ i, (x i)^2) := by
  simp_rw [mul_add, sum_add_distrib]
  have he : ∑ i, ∑ j, D i j*(x j)^2 = ∑ i, ∑ j, D i j*(x i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [hs i j]
  rw [he, ← two_mul, mul_assoc]
  gcongr
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem gap (a b t : ℝ) (ha : |a| ≤ b)
    (ht : b < t) : 0 < t-a := by linarith [le_abs_self a]

theorem reject (f s e a : ℝ) (hs : 0 < s) (hf : f ≤ -1/3000)
    (he : e ≤ s/16384) (ha : a ≤ s/8192) :
    s*f+e+a < 0 := by nlinarith

theorem accept (f s e a : ℝ) (hs : 0 < s) (hf : 0 ≤ f)
    (he : e < a) : 0 < s*f-e+a := by nlinarith

theorem round (x t : ℝ) (ht : 0 < t) :
    t*(⌊x/t⌋:ℝ) ≤ x ∧ x < t*(⌊x/t⌋:ℝ)+t := by
  have h := (le_div_iff₀ ht).mp (Int.floor_le (x/t))
  have g := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x/t))
  constructor <;> nlinarith

theorem orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (X : ι → κ → ℝ) (z : ι → ℝ) (r : ℝ)
    (h : ∀ i j, ∑ k, X i k * X j k = if i = j then r else 0) :
    ∑ k, (∑ i, z i * X i k)^2 = r * ∑ i, (z i)^2 := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [show ∀ j k, z i * X i k * (z j * X j k) =
    z i * z j * (X i k * X j k) from fun j k => by ring, ← mul_sum, h]
  simp [mul_ite]
  ring

theorem integerGap (f s e : ℝ) (hs : 0 < s) (hf : f ≤ -1/3000)
    (he : e ≤ 2*s) : 65536*s*f+e+8*s < 0 := by nlinarith

theorem positiveGap (f s e : ℝ) (hs : 0 < s) (hf : 0 ≤ f)
    (he : e ≤ 2*s) : 0 < 65536*s*f-e+8*s := by nlinarith

#print axioms integerGap
#print axioms positiveGap
#print axioms orthogonal
#print axioms flip
#print axioms same
#print axioms encode
#print axioms divide
#print axioms absolute
#print axioms row
#print axioms gap
#print axioms reject
#print axioms accept
#print axioms round

end BOC.HeightTint
