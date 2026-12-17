import Mathlib

namespace BOC.HeightAlcid

theorem fiber {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (e : ι ≃ ι) (hs : ∀ i, e i ∈ s ↔ i ∈ s)
    (hf : ∀ i ∈ s, f (e i) = -f i) : ∑ i ∈ s, f i = 0 := by
  have h : ∑ i ∈ s, f (e i) = ∑ i ∈ s, f i :=
    Finset.sum_equiv e (fun i => (hs i).symm) (fun _ _ => rfl)
  rw [Finset.sum_congr rfl hf, Finset.sum_neg_distrib] at h
  linarith

theorem corrected (p a r V h : ℝ) (hp : 0 ≤ p) (hb : p ≤ h)
    (ha : -1 ≤ a) (hc : a ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 1) (hv : 0 < V) :
    0 ≤ p - r*(1-a)/V + 2/V ∧ p-r*(1-a)/V + 2/V ≤ h+2/V := by
  have g : r*(1-a)/V ≤ 2/V :=
    div_le_div_of_nonneg_right (by nlinarith) hv.le
  have k : 0 ≤ r*(1-a)/V := div_nonneg (mul_nonneg hr (by linarith)) hv.le
  constructor <;> linarith

theorem bias (x a v : ℝ) : x-(1-a)*v=x-v+a*v := by ring

theorem exceptional (X z t : ℝ) (hx : 0 < X) (hz : 0 < z) (ht : 0 < t) :
    X^3/z/(X/t)^2=X*t^2/z := by field_simp

#print axioms fiber
#print axioms corrected
#print axioms bias
#print axioms exceptional

end BOC.HeightAlcid
