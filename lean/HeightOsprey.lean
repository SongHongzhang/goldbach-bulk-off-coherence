import Mathlib

namespace BOC.HeightOsprey

open Finset

theorem probability (l d : ℝ) (hd : 0 < d) (hl : 2*d ≤ l) :
    0 < d/(l-d) ∧ d/(l-d) ≤ 1 := by
  have h : 0 < l-d := by linarith
  exact ⟨div_pos hd h, (div_le_one h).mpr (by linarith)⟩

theorem meanWeight (l d p a : ℝ) (h : d < l) :
    p - (a-p)*(d/(l-d)) = (l*p-d*a)/(l-d) := by
  have he : l-d ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

def cube {ι : Type*} (corners : Finset ι) (v : ι → G) (f : G → ℝ) (x : G) : ℝ :=
  ∏ i ∈ corners, f (x + v i)

omit [Fintype G] in
theorem flippedCube {ι : Type*} (corners : Finset ι) (v : ι → G)
    (f g : G → ℝ) (x n : G) :
    cube corners v (fun y => f y * g (n-y)) x =
    cube corners v f x * cube corners (fun i => -v i) g (n-x) := by
  unfold cube
  rw [prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [sub_add_eq_sub_sub, sub_eq_add_neg (n-x)]

theorem averageCentre {ι : Type*} (corners : Finset ι) (v : ι → G)
    (f g : G → ℝ) :
    (∑ n : G, ∑ x : G, cube corners v (fun y => f y * g (n-y)) x) =
    (∑ x : G, cube corners v f x) *
    (∑ y : G, cube corners (fun i => -v i) g y) := by
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro x _
  simp_rw [flippedCube, ← mul_sum]
  have h := Equiv.sum_comp (Equiv.subRight x) (cube corners (fun i => -v i) g)
  rw [← h]
  rfl

theorem extraDirection (f : G → ℝ) :
    (∑ x : G, f x)^2 = ∑ d : G, ∑ x : G, f x * f (x+d) := by
  rw [sq, sum_mul, sum_comm (s := (univ : Finset G)) (t := (univ : Finset G))
    (f := fun d x => f x * f (x+d))]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  exact congrArg (fun z => f x * z) (Equiv.sum_comp (Equiv.addLeft x) f).symm

theorem crossBound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (t : ℝ) :
    2*t*(∑ i ∈ s, a i*b i) ≤
    (∑ i ∈ s, (a i)^2) + t^2 * ∑ i ∈ s, (b i)^2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i-t*b i)]

omit [Fintype G] in
theorem collision (x a b : G) : (x+a = x+b) ↔ a = b := add_left_cancel_iff

theorem perturb (x y u v : ℝ) :
    x*y-u*v = (x-u)*y + u*(y-v) := by ring

theorem dualBound (e t r c : ℝ) (he : 0 < e) (ht : t ≤ e*c+r) :
    (t-r)/e ≤ c := (div_le_iff₀ he).mpr (by nlinarith)

#print axioms probability
#print axioms meanWeight
#print axioms flippedCube
#print axioms averageCentre
#print axioms extraDirection
#print axioms crossBound
#print axioms collision
#print axioms perturb
#print axioms dualBound

end BOC.HeightOsprey
