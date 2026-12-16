import Mathlib

namespace BOC.HeightSpire

open Finset

theorem divideRoots {K : Type*} [Field K] (z u v : K) (hz : z^2 ≠ 1)
    (h : (z^2-1)*u = (z^2-1)*v) : u = v :=
  mul_left_cancel₀ (sub_ne_zero.mpr hz) h

theorem fold {ι : Type*} [Fintype ι] (b : ι → ℝ) (L : ℝ) (h : ∀ i, |b i| ≤ L) :
    ∑ i, (b i)^2 ≤ Fintype.card ι * L^2 := by
  have hh : ∀ i, (b i)^2 ≤ L^2 := fun i => by
    nlinarith [abs_le.mp (h i) |>.1, abs_le.mp (h i) |>.2]
  simpa using sum_le_sum (s := univ) (fun i _ => hh i)

theorem projection {E : Type*} [AddCommGroup E] {F : Type*} [AddCommGroup F]
    (f g : E →+ F) (h : ∀ u, f u = 0 → g u = 0)
    (x y : E) (e : f x = f y) : g x = g y := by
  rw [← sub_eq_zero,← map_sub]
  apply h
  rw [map_sub,e,sub_self]

theorem support {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ)
    (b : κ → ι → ℝ) (U : ℝ) (hi : ∀ i, a i ≤ ∑ j, b j i)
    (hj : ∀ j, ∑ i, b j i ≤ U) :
    ∑ i, a i ≤ Fintype.card κ * U := by
  refine (sum_le_sum (s := univ) (fun i _ => hi i)).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) (fun j _ => hj j)

theorem shell (X r V T : ℝ) (hr : 0 < r) (h : X / (4*r) ≤ V * (r*T)) :
    X ≤ 4*r^2*V*T := by
  have e := (div_le_iff₀ (by positivity : 0 < 4*r)).mp h
  linarith

theorem divisorLoss {ι : Type*} [Fintype ι] (r a b c : ι → ℝ) (L : ℝ)
    (h : ∀ i, a i ≤ r i * L + b i + c i) :
    ∑ i, a i ≤ (∑ i, r i)*L + (∑ i, b i) + ∑ i, c i := by
  simpa only [sum_add_distrib, sum_mul] using sum_le_sum (s := univ) (fun i _ => h i)

#print axioms divideRoots
#print axioms fold
#print axioms projection
#print axioms support
#print axioms shell
#print axioms divisorLoss

end BOC.HeightSpire
