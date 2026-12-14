import Mathlib

noncomputable section
namespace BOC.FlatSlice
open Finset

theorem isolated {p a b c d l : ℕ} (hp : p.Prime)
    (hb : 0 < b) (hb' : b < p) (hc : 0 < c) (hc' : c < p)
    (hpow : ∀ q : ℕ, q.Prime → q ∣ l → l=q ∨ q^2 ≤ l)
    (hlim : l < p^2) (he : p*a*d=l*c*b) : l=p ∧ a*d=c*b := by
  have hd : p ∣ l*c*b := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_right p a) d
  have h1 := (hp.dvd_mul.mp hd).resolve_right (fun h => (Nat.le_of_dvd hb h).not_gt hb')
  have h2 := (hp.dvd_mul.mp h1).resolve_right (fun h => (Nat.le_of_dvd hc h).not_gt hc')
  have h3 := (hpow p hp h2).resolve_right (not_le.mpr hlim)
  refine ⟨h3, ?_⟩
  rw [h3, mul_assoc, mul_assoc] at he
  exact Nat.eq_of_mul_eq_mul_left hp.pos he

theorem contract {ι κ τ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset τ)
    (a : ι → κ → ℝ) (b : ι → τ → ℝ) :
    (∑ j ∈ t, ∑ k ∈ u, (∑ i ∈ s, a i j*b i k)^2) ≤
      (∑ j ∈ t, ∑ i ∈ s, (a i j)^2)*(∑ k ∈ u, ∑ i ∈ s, (b i k)^2) := by
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  exact sum_le_sum fun k _ => sum_mul_sq_le_sq_mul_sq s (fun i => a i j) (fun i => b i k)

theorem projection {a b c : ℝ} (hb : 0 < b)
    (ha : b/2 ≤ a) (hs : a^2 ≤ b*c) : b/4 ≤ c := by
  apply le_of_mul_le_mul_left _ hb
  nlinarith [sq_nonneg (a-b/2)]

theorem capped {x y : ℝ} (hy : 0 ≤ y) :
    (x^2*y)^2 ≤ (x*min 1 y) * (x^3*(y+y^2)) := by
  rcases le_total 1 y with h|h
  · rw [min_eq_left h]
    nlinarith [show 0 ≤ x^4*y by positivity]
  · rw [min_eq_right h]
    nlinarith [show 0 ≤ x^4*y^3 by positivity]

theorem capSum {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, (x i)^2*y i)^2 ≤
      (∑ i ∈ s, x i*min 1 (y i)) * (∑ i ∈ s, (x i)^3*(y i+(y i)^2)) := by
  let a i := Real.sqrt (x i*min 1 (y i))
  let b i := Real.sqrt ((x i)^3*(y i+(y i)^2))
  have h1 : (∑ i ∈ s, (x i)^2*y i) ≤ ∑ i ∈ s, a i*b i := by
    refine sum_le_sum fun i hi => ?_
    have hxi := hx i hi
    have hyi := hy i hi
    dsimp [a,b]
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (capped hyi)
  have h2 := (pow_le_pow_left₀ (by
    refine sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hy i hi)) h1 2).trans
    (sum_mul_sq_le_sq_mul_sq s a b)
  have ha : ∀ i ∈ s, (a i)^2 = x i*min 1 (y i) := by
    intro i hi
    have := hx i hi
    have := hy i hi
    exact Real.sq_sqrt (by positivity)
  have hb : ∀ i ∈ s, (b i)^2 = (x i)^3*(y i+(y i)^2) := by
    intro i hi
    have := hx i hi
    have := hy i hi
    exact Real.sq_sqrt (by positivity)
  rwa [sum_congr rfl ha, sum_congr rfl hb] at h2

theorem target {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i*b i)^2 ≤ (∑ i ∈ s, (a i)^2)*(∑ i ∈ s, (b i)^2) :=
  sum_mul_sq_le_sq_mul_sq s a b

theorem positive {V d r : ℝ} (hV : 0 ≤ V) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : |d| ≤ r*min 1 V) : 0 ≤ V+d ∧ |d| ≤ r ∧ |d| ≤ r*V := by
  have h1 := hd.trans (mul_le_mul_of_nonneg_left (min_le_left 1 V) hr)
  have h2 := hd.trans (mul_le_mul_of_nonneg_left (min_le_right 1 V) hr)
  exact ⟨by nlinarith [(abs_le.mp h2).1], by simpa using h1, h2⟩

theorem signTest {e J x : ℝ} (he : 0 < e) (hx : |x| ≤ e/2)
    (hj : J = -2*e+x) : J < -e := by
  linarith [(abs_le.mp hx).2]

end BOC.FlatSlice
#print axioms BOC.FlatSlice.isolated
#print axioms BOC.FlatSlice.contract
#print axioms BOC.FlatSlice.projection
#print axioms BOC.FlatSlice.capped
#print axioms BOC.FlatSlice.capSum
#print axioms BOC.FlatSlice.target
#print axioms BOC.FlatSlice.positive
#print axioms BOC.FlatSlice.signTest
