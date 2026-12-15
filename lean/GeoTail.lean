import Mathlib

namespace BOC.GeoTail
open Finset

theorem resolvent {z x t : ℝ} (hx : 1-x*t ≠ 0) (hz : 1-z*t ≠ 0) :
    (1-x*t)⁻¹ - (1-z*t)⁻¹ = t*(x-z)/((1-x*t)*(1-z*t)) := by
  rw [mul_comm z t] at *
  field_simp
  ring

theorem step {x z t a b : ℝ} (hx : 1-x*t ≠ 0) (hz : 1-z*t ≠ 0)
    (hb : b ≠ 0) :
    a/((1-x*t)*b) - a/((1-z*t)*b) =
      a*t*(x-z)/((1-x*t)*(b*(1-z*t))) := by
  rw [mul_comm z t] at *
  field_simp
  ring

theorem errors {p q c d b v w r : ℝ}
    (h₀ : p-v = -r*c) (h₁ : q-w = d) :
    (p-b*q)-(v-b*w) = -(r*c+b*d) := by
  linear_combination h₀ - b*h₁

theorem density {b r c d : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hd : c ≤ d) : 0 ≤ r*c+b*d ∧ r*c+b*d ≤ (r+b)*d := by
  have : 0 ≤ d := le_trans hc hd
  exact ⟨by positivity, by nlinarith⟩

theorem rangeSplit {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    (f : ι → ℝ) (k : ℕ) (p : ℝ) (h : ∀ i ∈ s, f i ≤ 1)
    (hl : ∀ i ∈ s, v i ≤ k → f i ≤ p) (hp : 0 ≤ p) :
    ∑ i ∈ s, f i ≤ s.card*p + (s.filter fun i => k < v i).card := by
  calc
    _ ≤ ∑ i ∈ s, (p + if k < v i then (1:ℝ) else 0) := by
      refine sum_le_sum fun i hi => ?_
      split
      · linarith [h i hi]
      · rename_i he; simpa using hl i hi (by omega)
    _ = _ := by simp [sum_add_distrib]

theorem largeSplit {a b k m r : ℝ} (ha : a ≤ m) (hb : b ≤ r)
    (hk : m+r ≤ k) : a+b ≤ k := by linarith

theorem threshold {x k : ℝ} (hx : 0 < x) (hk : 0 < k) :
    2 < (2/k)/x ↔ k*x < 1 := by
  rw [lt_div_iff₀ hx, lt_div_iff₀ hk]
  constructor <;> intro h <;> linarith

theorem pgf {z t : ℝ} (h : z*t < 1) :
    t*(1-z)/(1-z*t) = 1-(1-t)/(1-z*t) ∧
    0 ≤ (1-z*t)⁻¹ := by
  have hp : 0 < 1-z*t := by linarith
  rw [mul_comm z t] at *
  exact ⟨by field_simp; ring, by positivity⟩

end BOC.GeoTail
#print axioms BOC.GeoTail.resolvent
#print axioms BOC.GeoTail.step
#print axioms BOC.GeoTail.errors
#print axioms BOC.GeoTail.density
#print axioms BOC.GeoTail.rangeSplit
#print axioms BOC.GeoTail.largeSplit
#print axioms BOC.GeoTail.threshold
#print axioms BOC.GeoTail.pgf
