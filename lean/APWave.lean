import Mathlib

noncomputable section
namespace BOC.APWave
open Finset

theorem translate {G : Type*} [AddCommGroup G] [Fintype G] {ι : Type*}
    (s : Finset ι) (u : ι → G) (w : ι → ℂ) (a z : G → ℂ)
    (hz : ∀ x y, z (x + y) = z x * z y) :
    (∑ i ∈ s, w i * z (u i)) * (∑ x, a x * z x) =
      ∑ x, (∑ i ∈ s, w i * a (x - u i)) * z x := by
  simp only [sum_mul]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (u i)) _ _ ?_
  intro x
  simp only [Equiv.coe_addRight, add_sub_cancel_right, hz]
  ring

theorem peak {G : Type*} [Fintype G] (b z : G → ℂ) (hz : ∀ x, ‖z x‖ = 1)
    {u t : ℂ} (he : u*t = ∑ x, b x*z x) :
    ‖u‖ * ‖t‖ ≤ ∑ x, ‖b x‖ := by
  rw [← norm_mul, he]
  simpa only [norm_mul, hz, mul_one] using
    norm_sum_le (univ : Finset G) (fun x => b x*z x)

theorem mass {ι : Type*} (s : Finset ι) (f : ι → ℝ) {R : ℝ}
    (ha : 3 * R ≤ ∑ i ∈ s, |f i|) (hs : |∑ i ∈ s, f i| ≤ R) :
    R ≤ ∑ i ∈ s, max (f i) 0 ∧ R ≤ ∑ i ∈ s, max (-f i) 0 := by
  have ep : (∑ i ∈ s, |f i|) + (∑ i ∈ s, f i) = 2 * ∑ i ∈ s, max (f i) 0 := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rcases le_total 0 (f i) with h|h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  have en : (∑ i ∈ s, |f i|) - (∑ i ∈ s, f i) = 2 * ∑ i ∈ s, max (-f i) 0 := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rcases le_total 0 (f i) with h|h
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
      ring
  obtain ⟨h1,h2⟩ := abs_le.mp hs
  constructor <;> linarith

theorem many {ι : Type*} (s : Finset ι) (f : ι → ℝ) {R d U : ℝ}
    (hd : 0 ≤ d) (hu : 0 ≤ U) (hf : ∀ i ∈ s, f i ≤ U)
    (h : (s.card : ℝ)*d + R ≤ ∑ i ∈ s, max (f i) 0) :
    R ≤ ((s.filter fun i => d ≤ f i).card : ℝ)*U := by
  classical
  have hb : (∑ i ∈ s, max (f i) 0) ≤ ∑ i ∈ s, (d + if d ≤ f i then U else 0) := by
    apply sum_le_sum
    intro i hi
    split <;> apply max_le <;> linarith [hf i hi]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hb
  linarith

theorem barrier {B U H M A : ℝ} (hU : 0 < U) (hH : 0 ≤ H)
    (hE : B*U ≤ H*M) (hm : M ≤ U*A) : B ≤ H*A := by
  apply le_of_mul_le_mul_right _ hU
  calc
    B*U ≤ H*M := hE
    _ ≤ H*(U*A) := mul_le_mul_of_nonneg_left hm hH
    _ = H*A*U := by ring

theorem endpoint {x a U : ℝ} (hx : x = U ∨ x = -a) :
    x^2 = (U-a)*x+U*a := by
  rcases hx with rfl|rfl <;> ring

end BOC.APWave
#print axioms BOC.APWave.translate
#print axioms BOC.APWave.peak
#print axioms BOC.APWave.mass
#print axioms BOC.APWave.many
#print axioms BOC.APWave.barrier
#print axioms BOC.APWave.endpoint
