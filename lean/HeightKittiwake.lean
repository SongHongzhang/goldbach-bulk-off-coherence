import Mathlib
namespace BOC.HeightKittiwake
open Finset

theorem block {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (B : ℝ) (h : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, f i| ≤ s.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum h

theorem collisions {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (B g : ℝ) (h : ∀ i ∈ s, ‖f i‖ ≤ B) (k : (s.card:ℝ) ≤ g) :
    ‖∑ i ∈ s, f i‖^2 ≤ g * s.card * B^2 := by
  have v : ‖∑ i ∈ s, f i‖ ≤ s.card * B := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum h
  calc
    _ ≤ ((s.card:ℝ)*B)^2 := by gcongr
    _ = (s.card:ℝ)*s.card*B^2 := by ring
    _ ≤ _ := by gcongr

theorem common {d r W : ℕ} :
    Nat.gcd (d*r) W ∣ Nat.gcd d W * Nat.gcd r W := by
  let u := Nat.gcd (d*r) W
  obtain ⟨a,b,ha,hb,e⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (d*r) W)
  have h : a*b ∣ W := e ▸ Nat.gcd_dvd_right (d*r) W
  rw [← e]
  exact Nat.mul_dvd_mul (Nat.dvd_gcd ha (dvd_trans (dvd_mul_right _ _) h))
    (Nat.dvd_gcd hb (dvd_trans (dvd_mul_left _ _) h))

theorem gain (d g q : ℝ) (hd : 0 < d) (hg : 0 < g) (hq : 0 < q)
    (h : q ≤ d/g) : g/d ≤ 1/q := by
  rw [le_div_iff₀ hg] at h
  rw [div_le_div_iff₀ hd hq]
  nlinarith

theorem scale (d r g G : ℝ) (hd : 0 < d) (hr : 0 < r) :
    d^2*(d*r)*(g*G)/(d*r)^4 = (g/d)*(G/r^3) := by
  field_simp

theorem tail (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hz : y ≤ z) :
    x/z ≤ x/y := by gcongr

theorem short {q n : ℕ} (h : q ≤ n) :
    (n/q+1)*q ≤ 2*n := by
  rw [add_mul, one_mul]
  have := Nat.div_mul_le_self n q
  omega

theorem singlePrime (p : ℝ) (hp : 2 < p) :
    (1+1/(p-1))/(1-1/(p-1)^2) = (p-1)/(p-2) := by
  have h : p-1 ≠ 0 := by linarith
  have h' : p-2 ≠ 0 := by linarith
  have k : 1-1/(p-1)^2 ≠ 0 := by
    apply ne_of_gt
    have : 1 < (p-1)^2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr this)
  rw [div_eq_div_iff k h']
  field_simp
  ring

#print axioms block
#print axioms collisions
#print axioms common
#print axioms gain
#print axioms scale
#print axioms tail
#print axioms short
#print axioms singlePrime
end BOC.HeightKittiwake
