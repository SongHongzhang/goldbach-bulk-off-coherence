import Mathlib

namespace BOC.HeightMagpieJay

theorem reflect {G : Type*} [Group G] (a : G) (n x : ℤ) :
    a^(n-x)=a^n*a^(-x) := by rw [sub_eq_add_neg,zpow_add]

theorem move {G : Type*} [Group G] (a : G) (m s x : ℤ) :
    a^(m+s-x)=a^m*a^s*a^(-x) := by rw [reflect,zpow_add]

theorem pairing {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℤ) :
    (A*B).trace = ∑ i, ∑ j, A i j * B j i := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem jump (u v p r : ℤ) (h : p ∣ v-u) (hr : v-u=p*r) :
    v = u+p*r ∧ p ∣ v-u := by exact ⟨by linarith,h⟩

theorem twoLift (p a t b : ℤ) (hp : 1 < p)
    (h : p^2 ∣ a-t) (hb : p^2 ∣ b-(t+p)) (he : p^2 ∣ a-b) : False := by
  have hh : p^2 ∣ p := by
    convert dvd_sub (dvd_sub h hb) he using 1
    ring
  have := Int.le_of_dvd (by omega : 0 < p) hh
  nlinarith

theorem signedGap (u a b M e : ℝ) (hu : u=(a-b)-M+e) :
    M+b-a = -u+e := by linarith

theorem budget (u a b M e : ℝ) (hu : u=(a-b)-M+e)
    (h : M+b-a ≤ 1/2304) (he : |e| ≤ 1/2304) :
    -(1/1152) ≤ u := by
  rw [abs_le] at he
  linarith

#print axioms reflect
#print axioms move
#print axioms pairing
#print axioms jump
#print axioms twoLift
#print axioms signedGap
#print axioms budget

end BOC.HeightMagpieJay
