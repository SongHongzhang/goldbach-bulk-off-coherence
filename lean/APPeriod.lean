import Mathlib

noncomputable section
namespace BOC.APPeriod
open Finset

theorem mean {U a ρ : ℝ} (hr : ρ < 1) (h : U+a ≠ 0) :
    U*ρ/(1-ρ)-a = (U+a)*(ρ-a/(U+a))/(1-ρ) := by
  have h1 : 0 < 1-ρ := by linarith
  field_simp
  ring

theorem flip {z c : ℂ} {p q : ℕ} (h : z^p = -1) :
    c * z^(p*(2*q+1)) = -c := by
  rw [pow_mul, h, pow_add, pow_mul]
  simp

theorem phase {ν s Q k N g v l j : ℝ} (hQ : 0 < Q) (hN : 0 < N)
    (ha : ν*s-l*Q=g*v) (hb : l+k*s=j*N) :
    (ν*s/Q+k*s)/N = j+g*v/(Q*N) := by
  rw [← ha]
  field_simp
  linear_combination Q * hb

theorem packing {a b c d D : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hb' : b ≤ 2*D) (hd' : d ≤ 2*D) (h : 1 ≤ |a*d-c*b|) :
    1/(4*D^2) ≤ |a/b-c/d| := by
  have hD : 0 < D := by linarith
  rw [div_sub_div _ _ hb.ne' hd.ne', abs_div, abs_of_pos (mul_pos hb hd)]
  rw [mul_comm c b] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : b*d ≤ 4*D^2 := by nlinarith [mul_le_mul hb' hd' hd.le (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4*D^2)]

theorem row {ι : Type*} (s : Finset ι) (f : ι → ℝ) {T K : ℝ}
    (ht : 0 < T) (hn : (s.card:ℝ) ≤ K*T^2) (hf : ∀ i ∈ s, |f i| ≤ 1) :
    ∑ i ∈ s, (f i/T)^2 ≤ K := by
  simp_rw [div_pow]
  rw [← sum_div, div_le_iff₀ (by positivity : 0 < T^2)]
  refine le_trans ?_ hn
  simpa using sum_le_sum (s := s) (f := fun i => (f i)^2) (g := fun _ => (1:ℝ))
    (fun i hi => by nlinarith [sq_le_sq.mpr (show |f i| ≤ |(1:ℝ)| by simpa using hf i hi)])

theorem twoBounds {w v Q A : ℝ}
    (h1 : A ≤ Q/w) (h2 : A ≤ Q/v) : A ≤ Q/max w v := by
  rcases le_total w v with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem largeBox {D V Q N : ℝ} (hd : 0 < D) (hv : 0 < V) (hq : 0 < Q)
    (hn : 0 ≤ N) (h : Q ≤ D*V) :
    (1+D*V/Q)*(N/(D*V)) ≤ 2*N/Q := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem smallBox {D V Q N : ℝ} (hq : 0 < Q)
    (hn : 0 ≤ N) (h : D*V ≤ Q) :
    (1+D*V/Q)*N ≤ 2*N := by
  have hh := (div_le_one hq).mpr h
  exact mul_le_mul_of_nonneg_right (by linarith) hn

end BOC.APPeriod
#print axioms BOC.APPeriod.mean
#print axioms BOC.APPeriod.flip
#print axioms BOC.APPeriod.phase
#print axioms BOC.APPeriod.packing
#print axioms BOC.APPeriod.row
#print axioms BOC.APPeriod.twoBounds
#print axioms BOC.APPeriod.largeBox
#print axioms BOC.APPeriod.smallBox
