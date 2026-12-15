import Mathlib

namespace BOC.AxisCover

def M : ℕ := 7826636365120927420522184716864922098546500494682195
def a : ℕ := 5479695910613447432498886668430514201414381971924343

theorem units : 0 < a ∧ a < M ∧ a ≠ M-a ∧ Nat.Coprime a M ∧ Nat.Coprime (M-a) M := by
  decide +kernel

theorem period : 2^720 ≡ 1 [MOD M] := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem table : ∀ j : Fin 720, 1 < Nat.gcd (a+2^j.val) M ∧
    1 < Nat.gcd (M-a+2^j.val) M := by
  decide +kernel

theorem reduce (j : ℕ) : 2^j ≡ 2^(j%720) [MOD M] := by
  have h := period.pow (j/720)
  rw [← pow_mul, one_pow] at h
  calc
    2^j = 2^(j%720)*2^(720*(j/720)) := by rw [← pow_add, Nat.mod_add_div]
    _ ≡ 2^(j%720)*1 [MOD M] := h.mul_left _
    _ = _ := mul_one _

theorem cover (j : ℕ) :
    1 < Nat.gcd (a+2^j) M ∧ 1 < Nat.gcd (M-a+2^j) M := by
  rw [((reduce j).add_left a).gcd_eq, ((reduce j).add_left (M-a)).gcd_eq]
  exact table ⟨j%720, Nat.mod_lt _ (by decide)⟩

theorem plus (x j : ℕ) (hx : x ≡ a [MOD M] ∨ x ≡ M-a [MOD M]) :
    1 < Nat.gcd (x+2^j) M := by
  rcases hx with h | h
  · rw [(h.add_right _).gcd_eq]
    exact (cover j).1
  · rw [(h.add_right _).gcd_eq]
    exact (cover j).2

theorem opposite (x y : ℕ) (h : (x+y) ≡ 0 [MOD M]) :
    Nat.gcd x M = Nat.gcd y M := by
  rw [Nat.gcd_comm x, Nat.gcd_comm y]
  have hd := Nat.modEq_zero_iff_dvd.mp h
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right M x)).mp
      (dvd_trans (Nat.gcd_dvd_left M x) hd)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right M y)).mp
      (dvd_trans (Nat.gcd_dvd_left M y) hd)

theorem minus (x j : ℕ) (hj : 2^j ≤ x)
    (hx : x ≡ a [MOD M] ∨ x ≡ M-a [MOD M]) :
    1 < Nat.gcd (x-2^j) M := by
  have hm : a + (M-a) = M := Nat.add_sub_of_le units.2.1.le
  rcases hx with h | h
  · have eq : x-2^j+(M-a+2^j) = x+(M-a) := by omega
    rw [opposite _ (M-a+2^j) (by rw [eq]; exact (h.add_right _).trans (by rw [hm]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))]
    exact (cover j).2
  · have eq : x-2^j+(a+2^j) = x+a := by omega
    rw [opposite _ (a+2^j) (by rw [eq]; exact (h.add_right _).trans (by rw [add_comm (M-a), hm]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))]
    exact (cover j).1

end BOC.AxisCover
#print axioms BOC.AxisCover.units
#print axioms BOC.AxisCover.period
#print axioms BOC.AxisCover.table
#print axioms BOC.AxisCover.reduce
#print axioms BOC.AxisCover.cover
#print axioms BOC.AxisCover.plus
#print axioms BOC.AxisCover.opposite
#print axioms BOC.AxisCover.minus
