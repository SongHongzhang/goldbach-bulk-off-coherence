import Mathlib
namespace BOC.HeightTreepie
open Finset

theorem phase (a w z c j l : ℤ) :
    (j*a+l*c)*(w+c*z)-j*a*w = c*(l*w+j*a*z+l*c*z) := by ring

theorem baseFreq (m u v q t n : ℤ) (e : m*t=n-u-q*v) :
    u+q*v+m*t=n := by linarith

theorem conductor {f m c : ℕ} (hf : 0 < f) (e : f ∣ m*c) : f / f.gcd m ∣ c := by
  have hp : 0 < f.gcd m := Nat.gcd_pos_of_pos_left m hf
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left f m), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right f m)]
  exact e

theorem separate {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (r : ℝ)
    (u : ∑ i ∈ s, (x i)^2 ≤ r) (v : ∑ i ∈ s, (y i)^2 ≤ r) :
    ∑ i ∈ s, x i*y i ≤ r := by
  have h : ∑ i ∈ s, (2*(x i*y i)) ≤ ∑ i ∈ s, ((x i)^2+(y i)^2) :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i-y i)]
  rw [← mul_sum, sum_add_distrib] at h
  linarith

theorem minorScale (D m x : ℝ) (hm : 0 < m)
    (a b : ℝ) (e : |a-b| ≤ D/x) : |m*a-m*b| ≤ m*D/x := by
  rw [← mul_sub, abs_mul, abs_of_pos hm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left e hm.le

theorem normalize (m t r q s : ℝ) (hm : 0 < m) (ht : 0 < t) (hq : 0 < q) :
    m*r/q*(s*t/m)/t^2=r*s/(q*t) := by field_simp

theorem localUnit (p : ℝ) (hp : 2 < p) :
    p/((p-1)^2*(1-1/(p-1)^2))=1/(p-2) := by
  have u : 0 < p-1 := by linarith
  have v : 0 < p-2 := by linarith
  have w : 0 < (p-1)^2-1 := by nlinarith
  field_simp
  ring

theorem localZero (p : ℝ) (hp : 1 < p) :
    p/((p-1)^2*(1+1/(p-1)))=1/(p-1) := by
  have h : 0 < p-1 := by linarith
  field_simp
  ring

theorem sameMask (p a b z : ℤ) (h : p ∣ a-b) : p ∣ z-a ↔ p ∣ z-b := by
  constructor
  · intro g
    convert dvd_add g h using 1
    ring
  · intro g
    convert dvd_sub g h using 1
    ring

#print axioms phase
#print axioms baseFreq
#print axioms conductor
#print axioms separate
#print axioms minorScale
#print axioms normalize
#print axioms localUnit
#print axioms localZero
#print axioms sameMask
end BOC.HeightTreepie
