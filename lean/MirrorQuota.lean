import Mathlib

namespace BOC.MirrorQuota

theorem modThree {p r : ℕ} (hp : p % 3 ≠ 0) (hr : r % 3 ≠ 0) :
    (p+r) % 3 = 0 ∨ p % 3 = r % 3 := by omega

theorem saving {H t p l M : ℝ} (hH : 120 ≤ H) (ht : t ≤ 1/100)
    (hp : H/3 ≤ p) (hl : l ≤ 3*p/4+1/2) (hm : M ≤ H/100) :
    H/16 ≤ (1-t)*p-l-M := by
  have : 0 ≤ p := by linarith
  nlinarith [mul_le_mul_of_nonneg_right ht this]

theorem exchange {H M v x y : ℝ} (hH : 0 < H) (hm : M ≤ H/100)
    (hv : 0 < v) (hx : H/16 ≤ x) (hy : y ≤ M) :
    0 < v*x-v*y := by
  rw [← mul_sub]
  exact mul_pos hv (by linarith)

theorem gap {H x y : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x) (hy : y ≤ x) :
    H*x/20 ≤ H*x/16-H*y/100 := by
  nlinarith [mul_le_mul_of_nonneg_left hy hH]

theorem change {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : ∀ u v, B u v = B v u)
    (a f g : V) :
    (2*B a g-B g g)-(2*B a f-B f f) =
      B (2 • a-(f+g)) (g-f) := by
  simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply,
    two_smul]
  rw [h g f]
  ring

theorem solve {u v d : ℝ} (hu : 0 < u) (hd : 0 ≤ u^2-v*d) :
    let m := d/(u+Real.sqrt (u^2-v*d))
    2*u*m-v*m^2 = d := by
  dsimp only
  have h := Real.sq_sqrt hd
  have hp : 0 < u+Real.sqrt (u^2-v*d) := by positivity
  field_simp
  rw [mul_comm v d] at h
  linear_combination -d*h

theorem expansion {u v d m l : ℝ} (h : 2*u*m-v*m^2 = d) :
    2*m-d*(1+l) = (1+l)*(v*m^2)+2*m*(1-(1+l)*u) := by
  linear_combination (1+l)*h

end BOC.MirrorQuota
#print axioms BOC.MirrorQuota.modThree
#print axioms BOC.MirrorQuota.saving
#print axioms BOC.MirrorQuota.exchange
#print axioms BOC.MirrorQuota.gap
#print axioms BOC.MirrorQuota.change
#print axioms BOC.MirrorQuota.solve
#print axioms BOC.MirrorQuota.expansion
