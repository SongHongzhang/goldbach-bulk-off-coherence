import Mathlib

noncomputable section
namespace BOC.LocalRoot

theorem root {t : ℝ} (ht : t ≤ 1) :
    2*(1-Real.sqrt (1-t)) - (1-Real.sqrt (1-t))^2 = t := by
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr ht)]

theorem lower {t x z : ℝ} (h : z^2 ≤ 1-t)
    (hx : x ≤ 1-Real.sqrt (1-t)+z/2) : z/2 ≤ 1-x := by
  have h1 := Real.le_sqrt_of_sq_le h
  linarith

theorem clip (k τ : ℝ) :
    1-k-min τ (1-k) = 1-τ-k+max 0 (τ-(1-k)) := by
  rcases le_total τ (1-k) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

theorem nearest (a b : ℤ) (x δ : ℝ) (hδ : 3*δ < 1)
    (ha : |x-a| ≤ δ) (hb : |2*x-b| ≤ δ) : b = 2*a := by
  rw [abs_le] at ha hb
  have h : -1 < (b:ℝ)-2*a ∧ (b:ℝ)-2*a < 1 := by constructor <;> linarith
  have h' : (-1:ℤ) < b-2*a ∧ b-2*a < 1 := by exact_mod_cast h
  omega

theorem square {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a u : V) (hs : P a u = P u a) :
    P (a-u) (a-u) = P a a - (2*P a u-P u u) := by
  simp only [map_sub, LinearMap.sub_apply]
  linarith

theorem edge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b c d : V)
    (hs : ∀ x y, P x y = P y x) (h : P b c = P a d) (τ : ℝ) :
    let x := a-b
    let y := c-d
    (P (x-y) (x-y) - P (x+y) (x+y))/8 - τ*P a d =
      (1-τ)*P a d - (P a c + P b d)/2 := by
  dsimp only
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  linarith [hs c a, hs c b, hs d a, hs d b]

theorem pass {J F c E : ℝ} (he : |J-F-c| ≤ E) (hc : E ≤ c)
    (hf : -1/1152 ≤ F) : -1/1152 ≤ J := by
  linarith [(abs_le.mp he).1]

end BOC.LocalRoot
#print axioms BOC.LocalRoot.root
#print axioms BOC.LocalRoot.lower
#print axioms BOC.LocalRoot.clip
#print axioms BOC.LocalRoot.nearest
#print axioms BOC.LocalRoot.square
#print axioms BOC.LocalRoot.edge
#print axioms BOC.LocalRoot.pass
