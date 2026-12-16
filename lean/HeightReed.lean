import Mathlib

namespace BOC.HeightReed

open Finset

theorem phase (z : ℂ) (m k : ℕ) (h : z^m = -1) : z^(m*k) = (-1)^k := by
  rw [pow_mul,h]

theorem removeCommon (x y w t : ℕ) (hw : w ∣ t)
    (hx : Nat.Coprime x t) (e : x+y = w) : Nat.Coprime x y := by
  have h := hx.of_dvd_right hw
  subst w
  simpa using h

theorem productLog (x y : ℝ) (h : 0 < x^2+y^2) :
    Real.log (Real.sqrt (x^2+y^2)) = Real.log (x^2+y^2)/2 :=
  Real.log_sqrt h.le

theorem logRound (x y R : ℝ) (hx : R ≤ x) (hy : R ≤ y) (hR : 0 < R)
    (hd : |x-y| ≤ 1) : R * |Real.log x - Real.log y| ≤ 1 := by
  have a : ∀ u v : ℝ, R ≤ u → R ≤ v → u-v ≤ 1 → Real.log u - Real.log v ≤ 1/R := by
    intro u v hu hv h
    have up : 0 < u := by linarith
    have vp : 0 < v := by linarith
    rw [← Real.log_div up.ne' vp.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one vp.ne']
    exact div_le_div₀ (by norm_num) h hR hv
  rw [mul_comm, ← le_div_iff₀ hR, abs_le]
  exact ⟨by linarith [a y x hy hx (by linarith [(abs_le.mp hd).1])],
    a x y hx hy (abs_le.mp hd).2⟩

theorem referenceUpper (R f : ℝ) (hr : 0 < R) (h : 0 < R+f) :
    R * (Real.log (R+f) - Real.log R) ≤ f := by
  rw [← Real.log_div h.ne' hr.ne']
  have e := Real.log_le_sub_one_of_pos (div_pos h hr)
  rw [div_sub_one hr.ne',add_sub_cancel_left] at e
  rw [mul_comm]
  exact (le_div_iff₀ hr).mp e

theorem fourSquares (x y u v : ℝ) :
    (x*u-y*v)^2 + (x*v+y*u)^2 = (x^2+y^2)*(u^2+v^2) := by ring

theorem direction (x f δ : ℝ) (hx : 0 ≤ x) (h : x ≤ f+δ) : -δ ≤ f := by linarith

#print axioms phase
#print axioms removeCommon
#print axioms productLog
#print axioms logRound
#print axioms referenceUpper
#print axioms fourSquares
#print axioms direction

end BOC.HeightReed
