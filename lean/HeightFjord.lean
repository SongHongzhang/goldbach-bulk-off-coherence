import Mathlib

namespace BOC.HeightFjord

open Finset

theorem smallFactor (p q : ℕ) (hp : 2 ≤ p) (hq : q < p) :
    q ^ 2 + 1 < p ^ 2 := by
  nlinarith

theorem oneRoot (p q r : ℕ) (hp : Nat.Prime p) (hq : q < p) (hr : r < p)
    (hqr : p < q+r) (hu : p ∣ q^2+1) (hv : p ∣ r^2+1) : q = r := by
  wlog h : r ≤ q generalizing q r
  · exact (this r q hr hq (by omega) hv hu (by omega)).symm
  have he : (q-r)*(q+r)+(r^2+1) = q^2+1 := by
    have h' : q-r+r = q := Nat.sub_add_cancel h
    nlinarith [congrArg (fun x : ℕ => x^2) h']
  have hd : p ∣ (q-r)*(q+r) := by
    apply (Nat.dvd_add_left hv).mp
    rwa [he]
  rcases hp.dvd_mul.mp hd with h₁ | h₂
  · by_contra hn
    have := Nat.le_of_dvd (by omega : 0 < q-r) h₁
    omega
  · obtain ⟨k,hk⟩ := h₂
    rcases le_or_gt k 1 with hs | hs
    · nlinarith
    · nlinarith

theorem visible (u v : ℤ) (h : -1 ≤ u) (h' : u ≤ 1) (hv : v = 1 ∨ v = -1) :
    u-2*v ≠ 0 := by omega

theorem separation (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (h : a*d < c*b) :
    1 / ((b:ℝ)*d) ≤ (c:ℝ)/d - (a:ℝ)/b := by
  have hh : (a:ℝ)*d+1 ≤ (c:ℝ)*b := by exact_mod_cast (show a*d+1 ≤ c*b by omega)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp
  linarith

theorem tailProduct (x r : ℝ) :
    (1-(-x)/r) = (1+x/r) := by ring

theorem weightedCost {ι : Type*} (S : Finset ι) (c x e : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ S, |e i| ≤ x i*b) :
    |∑ i ∈ S, c i * e i| ≤ (∑ i ∈ S, |c i| * x i)*b := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem primitive (x y : ℝ) (k : ℕ) :
    (y^(k+1)-x^(k+1))/(k+1:ℝ) =
      y^(k+1)/(k+1:ℝ) - x^(k+1)/(k+1:ℝ) := by ring

theorem oriented (x b f g δ : ℝ) (hb : 0 ≤ b) (hx : x ≤ 0)
    (he : |(-b*x)-(f-g)| ≤ δ) : g-δ ≤ f := by
  linarith [(abs_le.mp he).2, mul_nonpos_of_nonneg_of_nonpos hb hx]

#print axioms smallFactor
#print axioms oneRoot
#print axioms visible
#print axioms separation
#print axioms tailProduct
#print axioms weightedCost
#print axioms primitive
#print axioms oriented

end BOC.HeightFjord
