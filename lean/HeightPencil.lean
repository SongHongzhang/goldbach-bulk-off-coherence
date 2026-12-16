import Mathlib

namespace BOC.HeightPencil
open Finset
variable {ι : Type*}

def content (s : Finset ι) (f : ι → ℤ) : ℤ := s.gcd f

theorem shifts (s : Finset ι) (u v : ι → ℤ) (a t : ℤ) :
    let D := content s (fun i => a*u i+v i)
    D ∣ content s (fun i => t*u i+v i) ↔ ∀ i ∈ s, D ∣ (t-a)*u i := by
  intro D
  unfold content
  rw [Finset.dvd_gcd_iff]
  have h (i : ι) (hi : i ∈ s) : D ∣ a*u i+v i := Finset.gcd_dvd hi
  constructor
  · intro ht i hi
    rw [show (t-a)*u i = t*u i+v i-(a*u i+v i) by ring]
    exact dvd_sub (ht i hi) (h i hi)
  · intro ht i hi
    rw [show t*u i+v i = (t-a)*u i+(a*u i+v i) by ring]
    exact dvd_add (ht i hi) (h i hi)

theorem freeRow (s : Finset ι) (f : ι → ℤ) (d : ℤ)
    (h : ∀ i ∈ s, d ∣ f i) : d ∣ content s f := by
  exact Finset.dvd_gcd h

theorem pivot (s : Finset ι) (u v : ι → ℤ) (a : ℤ) (i : ι) (hi : i ∈ s)
    (hu : u i = 1) : content s (fun j => a*u j+v j) ∣ a+v i := by
  have h : content s (fun j => a*u j+v j) ∣ a*u i+v i := Finset.gcd_dvd hi
  simpa only [hu, mul_one] using h

theorem period (d b h f g : ℤ) (hh : d ∣ b*h) (hb : b ∣ g) (hf : d ∣ f) :
    d ∣ f+h*g := by
  obtain ⟨k, rfl⟩ := hb
  rw [show h*(b*k) = b*h*k by ring]
  exact dvd_add hf (dvd_mul_of_dvd_left hh k)

theorem wedge (d u v r s a : ℤ) (h : d ∣ a*u+v) (k : d ∣ a*r+s) :
    d ∣ u*s-r*v := by
  rw [show u*s-r*v=(a*r+s)*u-(a*u+v)*r by ring]
  exact dvd_sub (dvd_mul_of_dvd_left k u) (dvd_mul_of_dvd_left h r)

theorem primitive (d x t a : ℤ) (hx : d ∣ x+a)
    (ht : d ∣ x+t) : d ∣ t-a := by
  rw [show t-a=(x+t)-(x+a) by ring]
  exact dvd_sub ht hx

theorem interlace (m n a b : ℕ) (h : n ≤ b) (e : a+n=m+b) :
    m ≤ a := by omega

theorem tilt (p q x y : ℝ) (hp : 0 ≤ p) (hq : p ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ x+y) : 0 ≤ q*x+p*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hx, mul_nonneg hp hy]

theorem positivePart (s : Finset ι) (x : ι → ℝ) (t : ℝ) :
    ∑ i ∈ s, max (t-x i) 0 =
    ((s.filter fun i => x i ≤ t).card : ℝ)*t - ∑ i ∈ s.filter (fun i => x i ≤ t), x i := by
  classical
  rw [show ((s.filter fun i => x i ≤ t).card : ℝ)*t =
    ∑ _i ∈ s.filter (fun i => x i ≤ t), t by simp]
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

theorem miss (u v a t : ℤ) (hu : u ≠ 0) (ha : a*u+v=0) (ht : t*u+v=0) : a=t := by
  exact mul_right_cancel₀ hu (by linarith)

#print axioms shifts
#print axioms freeRow
#print axioms pivot
#print axioms period
#print axioms wedge
#print axioms primitive
#print axioms interlace
#print axioms tilt
#print axioms positivePart
#print axioms miss

end BOC.HeightPencil
