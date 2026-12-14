import Mathlib

namespace BOC.MirrorKernel

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem split (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V)
    (hs : B x y = B y x) (he : B x x = B y y) :
    B (x+y) (x+y)/2 = B x x + B x y ∧
    B (x-y) (x-y)/2 = B x x - B x y := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  constructor <;> linarith

theorem edge (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b c d : V)
    (hs : ∀ x y, B x y = B y x) (h : B b c = B a d) :
    let x := a-b
    let y := c-d
    (B (x-y) (x-y) - B (x+y) (x+y))/8 =
      B a d - (B a c + B b d)/2 := by
  dsimp only
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  linarith [hs c a, hs c b, hs d a, hs d b]

theorem obstruction {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    {w c : ℝ} (h : |c| ≤ w) :
    0 ≤ ∑ i ∈ s, (w * (f i ^ 2 + g i ^ 2) - 2*c*f i*g i) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  apply sum_nonneg
  intro i _
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (f i+g i)),
    mul_nonneg (show 0 ≤ w+c by linarith) (sq_nonneg (f i-g i))]

theorem baseline {p : ℝ} (hp : 2 < p) :
    (1-1/(p-1)^2) * (1+1/(p-2)) * (1-1/p) = 1 ∧
    (-1/(p-2))*(1-1/p) + (1+1/(p-2))/p = 0 := by
  have h : 0 < p := by linarith
  have h₁ : 0 < p-1 := by linarith
  have h₂ : 0 < p-2 := by linarith
  constructor <;> field_simp <;> ring

theorem exponents {t k : ℝ} (ht : 0 < t) (hk : 0 < k)
    (h : 2*t+k < 1/2) :
    t + 1/2 - (1-k-t) < 0 ∧ 3*t - (1-k-t) < 0 ∧
    t - 1/2 < 0 ∧ t-3*t/2 < 0 := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end BOC.MirrorKernel

#print axioms BOC.MirrorKernel.split
#print axioms BOC.MirrorKernel.edge
#print axioms BOC.MirrorKernel.obstruction
#print axioms BOC.MirrorKernel.baseline
#print axioms BOC.MirrorKernel.exponents
