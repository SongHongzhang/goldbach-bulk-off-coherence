import Mathlib
namespace BOC.HeightEider

theorem normalize {K : Type*} [Field K] (h : (2:K) ≠ 0) :
    (2:K)⁻¹ * 2 = 1 ∧ (2:K)⁻¹ * 1 = 2⁻¹ := ⟨inv_mul_cancel₀ h, mul_one _⟩

theorem disjointShift (n v p t : ℕ) (hu : ¬p ∣ t) (hd : p ∣ n)
    (hv : v = n + t ∨ n = v + t) : ¬p ∣ v := by
  intro h
  rcases hv with h1 | h1
  · rw [h1] at h
    exact hu ((Nat.dvd_add_right hd).mp h)
  rw [h1] at hd
  exact hu ((Nat.dvd_add_right h).mp hd)

theorem reflect {G : Type*} [AddCommGroup G] (c k : G) :
    c-(c-k)=k ∧ (c-k=k ↔ c=k+k) :=
  ⟨sub_sub_cancel c k, sub_eq_iff_eq_add⟩

theorem uniqueFixed {G : Type*} [AddCommGroup G] (c : G)
    (h : Function.Bijective fun k : G => k+k) : ∃! k, c-k=k := by
  obtain ⟨x,hx⟩ := h.2 c
  exact ⟨x,(reflect c x).2.mpr hx.symm, fun y hy =>
    h.1 (((reflect c y).2.mp hy).symm.trans hx.symm)⟩

theorem halfPhase (x t : ℝ) :
    (Real.cos x + Real.cos (2*t-x))/2 = Real.cos t * Real.cos (x-t) := by
  rw [Real.cos_add_cos, show (x+(2*t-x))/2=t by ring,
    show (x-(2*t-x))/2=x-t by ring]
  ring

theorem contraction (x y : ℝ) : ((x+y)/2)^2 ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (x-y)]

theorem exchange (a b c d : ℝ) (h : b ≤ a) (g : d ≤ c) :
    (a+d)^2+(b+c)^2 ≤ (a+c)^2+(b+d)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

theorem pass {ι : Type*} [Fintype ι] (T : ι → ℝ) (s : Finset ι)
    (a g : ℝ) (h : ∀ i ∈ s, g ≤ T i) (ha : a ≤ g) :
    (s.card : ℝ) * (g-a)^2 ≤ ∑ i, (T i-a)^2 := by
  calc
    _ = ∑ _i ∈ s, (g-a)^2 := by simp
    _ ≤ ∑ i ∈ s, (T i-a)^2 := Finset.sum_le_sum fun i hi =>
      pow_le_pow_left₀ (sub_nonneg.mpr ha) (sub_le_sub_right (h i hi) a) _
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

#print axioms normalize
#print axioms disjointShift
#print axioms reflect
#print axioms uniqueFixed
#print axioms halfPhase
#print axioms contraction
#print axioms exchange
#print axioms pass
end BOC.HeightEider
