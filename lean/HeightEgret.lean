import Mathlib

namespace BOC.HeightEgret

open Finset

variable {R : Type*} [CommRing R]

theorem complement (A B i j : ℕ) (hi : i ≤ A) (hj : j ≤ B) :
    (A-i)+(B-j)=A+B-(i+j) := by omega

theorem conjugateScale (p q : R) (h : p*q=2) (C e : ℕ) (he : e ≤ C) :
    (p^e*q^(C-e))*(q^e*p^(C-e))=2^C := by
  calc
    _ = (p*q)^e*(p*q)^(C-e) := by simp only [mul_pow]; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le he, h]

theorem unitPair {K : Type*} [Field K] (x y : K) (h : x+y ≠ 0) :
    x*(2/(x+y))+(2/(x+y))*y=2 := by field_simp

theorem fourier {K : Type*} [Field K] (z : K) (Q : ℕ)
    (h : (-z)^Q = -1) (hz : z ≠ -1) :
    ∑ i ∈ range Q, (-z)^i=2/(1+z) := by
  have a := geom_sum_mul (-z) Q
  rw [h] at a
  apply (eq_div_iff (by intro he; apply hz; linear_combination he : 1+z ≠ 0)).mpr
  linear_combination -a

def score (u v : ℚ) : ℚ := u+v
def gain (u v : ℚ) : ℚ := score u v - score (u/2) (2*v)

theorem oneStep (u v : ℚ) : gain u v=u/2-v := by unfold gain score; ring

theorem cancel (u v : ℚ) :
    2*gain (2*u) (v/2) + gain (u/2) (2*v) - 3*gain u v = 3*u/4 := by
  simp only [oneStep]
  ring

def f (u v : ℚ) (j : ℕ) : ℚ := u * (2:ℚ)^(1:ℕ) / 2^j + v*2^j/2

def cell (u v : ℚ) (x b : ℕ) : ℚ :=
  2 * (f u v (1-x+(1-b)) + f u v (1+b)) +
    f u v (1-x+(1+b)) + f u v (1+(2-b)) + 3*f u v (1+x)

theorem cellValue (u v : ℚ) (x b : ℕ) (hx : x ≤ 1) (hb : b ≤ 1) :
    cell u v x b - cell u v 0 0 = 3*u/4*x*b := by
  interval_cases x <;> interval_cases b <;> norm_num [cell, f] <;> ring

theorem total {ι : Type*} [Fintype ι] (M : ℚ) (f g w : ι → ℚ)
    (h : ∀ i, 4*M*(f i-g i)=3*w i) :
    4*M*(∑ i, f i - ∑ i, g i)=3*∑ i, w i := by
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => h i

theorem recover (M Z Z₀ N d D : ℚ) (h : 4*M*(Z-Z₀)=3*(N*d+D)) :
    (4*M/3)*(Z-Z₀)-N*d=D := by linarith

#print axioms complement
#print axioms conjugateScale
#print axioms unitPair
#print axioms fourier
#print axioms oneStep
#print axioms cancel
#print axioms cellValue
#print axioms total
#print axioms recover

end BOC.HeightEgret
