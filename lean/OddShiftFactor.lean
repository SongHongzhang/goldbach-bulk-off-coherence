import Mathlib

namespace BOC.OddShiftFactor

theorem survives {d L m v s : ℕ} (hd : d ∣ L) (hm : L ∣ m)
    (hs : Nat.Coprime d s) (hv : v = m+s ∨ m = v+s) :
    d ∣ L / Nat.gcd L v := by
  let g := Nat.gcd L v
  have hgm : g ∣ m := (Nat.gcd_dvd_left L v).trans hm
  have hgv : g ∣ v := Nat.gcd_dvd_right L v
  have hgs : g ∣ s := by
    rcases hv with h|h
    · exact (Nat.dvd_add_right hgm).mp (h ▸ hgv : g ∣ m+s)
    · exact (Nat.dvd_add_right hgv).mp (h ▸ hgm : g ∣ v+s)
  apply (hs.of_dvd_right hgs).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left L v)]
  exact hd

theorem shift {d L m v : ℕ} (hd : d ∣ L) (hm : L ∣ m)
    (ho : Odd d) (i : ℕ) (hv : v = m+2^i ∨ m = v+2^i) :
    d ∣ L / Nat.gcd L v :=
  survives hd hm ((Nat.coprime_two_right.mpr ho).pow_right i) hv

end BOC.OddShiftFactor
#print axioms BOC.OddShiftFactor.survives
#print axioms BOC.OddShiftFactor.shift
