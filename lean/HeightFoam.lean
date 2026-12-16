import Mathlib

namespace BOC.HeightFoam

open Finset

theorem intersect (u v p q p' q' : ℤ) (hu : u ≠ v)
    (h : u*p+v*q = u*p'+v*q') (he : p+q=p'+q') : p=p' := by
  have hh : (u-v)*(p-p') = 0 := by linear_combination h - v*he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hu))

theorem diagonal (u v p p' : ℤ) (h : u*p+v*p=u*p'+v*p') (hv : 0 < u+v) :
    p=p' := by
  have g : (u+v)*(p-p')=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left hv.ne')

theorem balance {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∑ i, f i = 0) (hs : ∀ i, f i ^ 2 = 1) (i : ι) :
    ∑ j ∈ univ.erase i, f i * f j = -1 := by
  have h := add_sum_erase univ (fun j => f i * f j) (mem_univ i)
  have eq : ∑ j, f i * f j = 0 := by rw [← mul_sum, hf, mul_zero]
  rw [← sq, hs, eq] at h
  linarith

theorem offBlock (m : ℝ) (h : 2 ≤ m) : 2*m/(m-1) ≤ 4 := by
  rw [div_le_iff₀ (by linarith : 0 < m-1)]
  linarith

theorem signed (a s e : ℝ) (hs : s^2 = 1) :
    (1+a*s)*(1+e*a*s)-1 = (1+e)*a*s+e*a^2 := by
  linear_combination e*a^2*hs

theorem energy {ι : Type*} [Fintype ι] (f : ι → ℝ) (π : Equiv.Perm ι) :
    |∑ i, f i * f (π i)| ≤ ∑ i, f i^2 := by
  have h : ∑ i, f (π i)^2 = ∑ i, f i^2 := Equiv.sum_comp π (fun i => f i ^ 2)
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hb : ∑ i, |f i * f (π i)| ≤ ∑ i, (f i^2 + f (π i)^2)/2 := by
    refine sum_le_sum fun i _ => ?_
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (f i + f (π i))]
    · nlinarith [sq_nonneg (f i - f (π i))]
  rw [← sum_div, sum_add_distrib, h] at hb
  linarith

theorem shift {ι : Type*} [Fintype ι] (f : ι → ℝ) (π : Equiv.Perm ι)
    (hf : ∑ i, f i = 0) :
    ∑ i, ((1+f i)*(1+f (π i)) - 1) = ∑ i, f i*f (π i) := by
  have h : ∑ i, f (π i) = 0 := (Equiv.sum_comp π f).trans hf
  simp_rw [show ∀ a b : ℝ, (1+a)*(1+b)-1 = a+b+a*b from fun a b => by ring]
  rw [sum_add_distrib, sum_add_distrib, h, hf, zero_add, zero_add]

#print axioms intersect
#print axioms diagonal
#print axioms balance
#print axioms offBlock
#print axioms signed
#print axioms energy
#print axioms shift

end BOC.HeightFoam
