import Mathlib

namespace BOC.HeightWick

open Finset

theorem squareSum {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i, |v i|)^2 ≤ Fintype.card ι * ∑ i, (v i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) (fun i => |v i|)

theorem diagonal (r a b δ : ℝ) (ha : 0 < a) (hd : 0 ≤ δ)
    (hb : b ≤ (r+1)*a) (h : a ≤ δ*(b-a)) : 1 ≤ δ*r := by
  apply (mul_le_mul_iff_left₀ ha).mp
  nlinarith [mul_le_mul_of_nonneg_left hb hd]

theorem subsetFactor (x z : ℂ) : (1-x) + x*(1+z) = 1+x*z := by ring

theorem missing (x y u v p : ℕ) (hp : p.Prime) (hy : p ∣ u*x+v*y)
    (hn : ¬p ∣ u) (hu : p ∣ v) : p ∣ x := by
  have e := (Nat.dvd_add_left (dvd_mul_of_dvd_left hu y)).mp hy
  exact (hp.dvd_mul.mp e).resolve_left hn

theorem isolate (b a d : ℝ) (h : |b-a| ≤ d) (ha : 2*d ≤ |a|) :
    |a| / 2 ≤ |b| := by
  have g := abs_sub_abs_le_abs_sub a b
  rw [abs_sub_comm a b] at g
  linarith

theorem selected (w D f x y : ℝ) (hw : 0 < w)
    (hx : w*x = f+y) (hy : |y| ≤ D) (hf : |f| ≤ D) :
    |x| ≤ 2*D/w := by
  rw [le_div_iff₀ hw,mul_comm, ← abs_of_pos hw, ← abs_mul,hx]
  linarith [abs_add_le f y]

theorem logBudget (t L m : ℝ) (ht : 0 < t) (hL : 0 < L) (hm : 0 < m)
    (h : Real.log t = L) :
    Real.log (m/L) = L - 2*Real.log L - Real.log (t/(m*L)) := by
  rw [Real.log_div hm.ne' hL.ne',Real.log_div ht.ne' (by positivity),
    Real.log_mul hm.ne' hL.ne',h]
  ring

#print axioms squareSum
#print axioms diagonal
#print axioms subsetFactor
#print axioms missing
#print axioms isolate
#print axioms selected
#print axioms logBudget

end BOC.HeightWick
