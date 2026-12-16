import Mathlib

namespace BOC.HeightWeight

theorem telescope (u : ℕ → ℝ) (r : ℕ) :
    u 0 + ∑ j ∈ Finset.range r, (u (j+1)-u j) = u r := by
  rw [Finset.sum_range_sub]
  ring

theorem unitFactor (p t : ℝ) (hp : 1 < p) (ht : t < p) :
    (t-1)/(p-1) / (1-t/p) = p*(t-1)/((p-1)*(p-t)) := by
  have hp' : 0 < p := by linarith
  have hk : 0 < 1-t/p := sub_pos.mpr ((div_lt_iff₀ hp').mpr (by simpa))
  have hm : 0 < p-1 := by linarith
  have hn : 0 < p-t := by linarith
  field_simp

theorem rounded {ι : Type*} (s : Finset ι) (a u : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ s, 0 ≤ b*u i-a i ∧ b*u i-a i ≤ 1) :
    0 ≤ b * (∑ i ∈ s, u i) - ∑ i ∈ s, a i ∧
    b * (∑ i ∈ s, u i) - ∑ i ∈ s, a i ≤ s.card := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun i hi => (h i hi).1
  · simpa using (Finset.sum_le_sum (s:=s) (fun i hi => (h i hi).2))

theorem split (f g c : ℝ) : f*g = f + c*(g-1) + (f-c)*(g-1) := by ring

theorem tiny (s u v x : ℝ) (hv : 0 < v) (hu : x ≤ v*u) (hs : 0 ≤ s) :
    s*x/v ≤ s*u := by
  rw [div_le_iff₀ hv]
  nlinarith

theorem block (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1-x)+x/2 ≤ 1 ∧ 1/2 ≤ (1-x)+x/2 := by constructor <;> linarith

theorem main (v r d e f : ℝ)
    (h : v = d + f/2 + r/2 + e) :
    2*v - 2*d - f = r + 2*e := by rw [h]; ring

theorem signed (j a b t v c e : ℝ)
    (h : j = b*t-a+e) (g : 2*v=t+c) :
    j = 2*b*v - b*c - a + e := by rw [h, show t = 2*v-c by linarith]; ring

theorem transfer (x j : ℝ) (h : |j-x| ≤ 1/2304) (g : -1/2304 ≤ x) :
    -1/1152 ≤ j := by linarith [(abs_le.mp h).1]

theorem smallP (p : ℝ) (hp : 1 < p) :
    (p-1)⁻¹ / (1-1/p) = p/(p-1)^2 := by
  have h : 0 < p := by linarith
  have hd : 0 < 1-1/p := sub_pos.mpr ((div_lt_iff₀ h).mpr (by simpa))
  have hm : 0 < p-1 := by linarith
  field_simp

theorem onePass (b z k : ℝ) (hz : z ≤ b/2)
    (hk : k ≤ b/2) : z+k ≤ b := by linarith

theorem rare {ι : Type*} (s : Finset ι) (v : ι → ℝ) (h : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ v i) (hu : ∀ i ∈ s, v i ≤ h) :
    (∑ i ∈ s, (v i)^2) ≤ h * ∑ i ∈ s, v i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hu i hi) (hp i hi)

theorem cyclic (j a b t u v e : ℝ)
    (h : j = b*t-a+e) (g : 4*v=t-u) :
    j = 4*b*v+b*u-a+e := by
  rw [h, show t = 4*v+u by linarith]
  ring

#print axioms smallP
#print axioms onePass
#print axioms rare
#print axioms cyclic
#print axioms telescope
#print axioms unitFactor
#print axioms rounded
#print axioms split
#print axioms tiny
#print axioms block
#print axioms main
#print axioms signed
#print axioms transfer
end BOC.HeightWeight
