import Mathlib
namespace BOC.HeightBecard
open Finset

theorem reduced {f q d : ℕ} (h : f ∣ q / q.gcd d) :
    f * q.gcd d ∣ q := by
  have g := Nat.mul_dvd_mul_left (q.gcd d) h
  rwa [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)] at g

theorem levels (l f g : ℕ) (h : f ∣ l) (u : g ≤ l) :
    g * f * (l/f) ≤ l^2 := by
  rw [mul_assoc,Nat.mul_div_cancel' h,sq]
  exact Nat.mul_le_mul_right l u

theorem pay (f g l t : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (e : f*g*t ≤ l^2) :
    Real.sqrt (f*g) * Real.sqrt t ≤ l := by
  rw [← Real.sqrt_mul (mul_nonneg hf hg)]
  exact Real.sqrt_le_iff.mpr ⟨hl,e⟩

theorem merge (x d t : ℝ) : (x/d)*t=x*t/d := by ring

theorem localWeight (p : ℝ) (h : 2 < p) :
    (1+1/(p-1))/(1-1/(p-1)^2)=(p-1)/(p-2) := by
  have u : 0 < p-1 := by linarith
  have v : 0 < p-2 := by linarith
  have w : 0 < (p-1)^2-1 := by nlinarith
  field_simp
  ring

theorem nonzero (p : ℝ) (h : 1 < p) :
    (1+1/(p-1))*(1-1/p)=1 := by
  have u : 0 < p := by linarith
  have v : 0 < p-1 := by linarith
  field_simp
  ring

theorem twoSigns (a b t : ℝ) (h : t ≤ a+b) (g : |a-b| ≤ t/2) :
    t/4 ≤ a ∧ t/4 ≤ b := by
  rw [abs_le] at g
  constructor <;> linarith

theorem halfDifference (t x y : ℝ) (h : t ≤ x) (u : |y| ≤ t/2) :
    t/4 ≤ (x+y)/2 ∧ t/4 ≤ (x-y)/2 := by
  rw [abs_le] at u
  constructor <;> linarith

theorem rectangle (x n r : ℝ) (h : x ≤ n) (u : n ≤ 1.07*x)
    (e : r ≤ 0.78*n) (v : ℝ) (a : 0.9*x ≤ v) :
    0.06*x ≤ v-r := by linarith

#print axioms reduced
#print axioms levels
#print axioms pay
#print axioms merge
#print axioms localWeight
#print axioms nonzero
#print axioms twoSigns
#print axioms halfDifference
#print axioms rectangle
end BOC.HeightBecard
