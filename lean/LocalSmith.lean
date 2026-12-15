import Mathlib

noncomputable section
namespace BOC.LocalSmith
open Finset

-- The same finite support cannot be closed under two different reflections.
theorem apart {s : Finset ℤ} {a b : ℤ} (hab : a ≠ b)
    (ha : ∀ i ∈ s, a-i ∈ s) (hb : ∀ i ∈ s, b-i ∈ s) : s = ∅ := by
  by_contra h
  have hn := nonempty_iff_ne_empty.mpr h
  have hm := max'_mem s hn
  have h₁ := le_max' s _ (ha _ (hb _ hm))
  have h₂ := le_max' s _ (hb _ (ha _ hm))
  omega

theorem reflection {s : Finset ℤ} {a b : ℤ} (hab : a ≠ b)
    (x : ℤ → ZMod 3) (hs : ∀ i, x i ≠ 0 → i ∈ s)
    (ha : ∀ i ∈ s, x i + 2*x (a-i) = 0)
    (hb : ∀ i ∈ s, x i + 2*x (b-i) = 0) : ∀ i, x i = 0 := by
  let t := s.filter (fun i => x i ≠ 0)
  have step (v : ℤ) (hv : ∀ i ∈ s, x i + 2*x (v-i) = 0) :
      ∀ i ∈ t, v-i ∈ t := by
    intro i hi
    obtain ⟨ii, hx⟩ := mem_filter.mp hi
    have h : x (v-i) ≠ 0 := by
      intro he
      exact hx (by simpa [he] using hv i ii)
    exact mem_filter.mpr ⟨hs _ h, h⟩
  have ht : t = ∅ := apart hab (step a ha) (step b hb)
  intro i
  by_contra h
  have hi : i ∈ t := mem_filter.mpr ⟨hs i h, h⟩
  simp [ht] at hi

theorem block (x y : ℤ) :
    -(x+2*y)+2*(2*x+y) = 3*x ∧ 2*(x+2*y)-(2*x+y) = 3*y := by
  constructor <;> ring

theorem kernel (x y : ZMod 3) :
    (x+2*y = 0 ∧ 2*x+y = 0) ↔ x = y := by
  revert x y
  decide

def image {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (A B : V →ₗ[ZMod 3] V) (h : ∀ x, B (A x) = 0 → A x = 0) :
    LinearMap.range (B.comp A) ≃ₗ[ZMod 3] LinearMap.range A := by
  let f : LinearMap.range A →ₗ[ZMod 3] V := B.comp (LinearMap.range A).subtype
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨_, x, rfl⟩ hx
    exact Subtype.ext (h x hx)
  have hr : LinearMap.range (B.comp A) = LinearMap.range f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨A x, x, rfl⟩, rfl⟩
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  exact (LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective f hi).symm

theorem mass {c d e u : ℝ} :
    (c+u*e+u^2*d)-(d+u*e+u^2*c)=(1-u^2)*(c-d) := by ring

theorem firstScale {c d e : ℝ} :
    (9/4:ℝ)*((c+e/3+d/9)-(d+e/3+c/9))=2*(c-d) := by ring

theorem invisible {x z : ℤ} (h : x = 2*z) : 1 ≤ (1-x)^2 := by
  by_cases hz : z ≤ 0
  · nlinarith
  · have : 1 ≤ z := by omega
    nlinarith

end BOC.LocalSmith
#print axioms BOC.LocalSmith.apart
#print axioms BOC.LocalSmith.reflection
#print axioms BOC.LocalSmith.block
#print axioms BOC.LocalSmith.kernel
#print axioms BOC.LocalSmith.image
#print axioms BOC.LocalSmith.mass
#print axioms BOC.LocalSmith.firstScale
#print axioms BOC.LocalSmith.invisible
