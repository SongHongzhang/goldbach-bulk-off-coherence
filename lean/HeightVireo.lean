import Mathlib
namespace BOC.HeightVireo
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem sign {p d : ℕ} (hp : p.Prime) (h : p.Coprime d) :
    μ d = -μ (p*d) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime h, moebius_apply_prime hp]
  ring

theorem together {ι : Type*} (s : Finset ι) (a : ι → ℝ) (t : ℝ) :
    ∑ p ∈ s, -t * a p = -t * ∑ p ∈ s, a p := by rw [mul_sum]

theorem uniqueLarge {p q d e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 0 < e) (h : e < p) (k : p*d=q*e) : p=q ∧ d=e := by
  have g : p ∣ q*e := by rw [← k]; exact dvd_mul_right p d
  have v : p ∣ q := (hp.dvd_mul.mp g).resolve_right (by
    intro t; exact (not_le.mpr h) (Nat.le_of_dvd he t))
  have u : p=q := (Nat.prime_dvd_prime_iff_eq hp hq).mp v
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos k⟩

theorem complement (d p t n y : ℝ) (hd : 0 < d) (hp : 0 < p)
    (h : y=t*(d*p)) (u : y ≤ n) : t ≤ n/(d*p) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem oneLayer (r t y n : ℕ) (h : n < 2*r) (u : y ≤ n)
    (e : y=t*r) (k : 0 < y) : t=1 := by
  by_cases g : 2 ≤ t
  · have := Nat.mul_le_mul_right r g
    omega
  interval_cases t <;> simp_all

theorem zeroBlock (x n b c : ℝ) (h : x=0) :
    |c*(x-n/b)| = |c| * |n/b| := by rw [h, zero_sub, abs_mul, abs_neg]

theorem split (x y t : ℝ) (h : |x-y| ≤ t/3) (k : t ≤ x+y) :
    t/3 ≤ x ∧ t/3 ≤ y := by
  rw [abs_le] at h
  constructor <;> linarith

theorem tailPair (a b c : ℝ) (h : a+b=c) : b=c-a := by linarith

theorem survive (a b c h : ℝ) (ha : a ≥ h/2) (hb : |b| ≤ h/8)
    (hc : |c| ≤ h/8) : a-b-c ≥ h/4 := by
  linarith [le_abs_self b,le_abs_self c]

theorem thick (a b c : ℝ) (ha : 0.86 ≤ a) (ua : a ≤ 0.88)
    (hb : 0.86 ≤ b) (ub : b ≤ 0.88) (hc : 0.28 ≤ c) (uc : c ≤ 0.29) :
    1 ≤ a*b+c ∧ a*b+c ≤ 1.07 := by constructor <;> nlinarith

#print axioms sign
#print axioms together
#print axioms uniqueLarge
#print axioms complement
#print axioms oneLayer
#print axioms zeroBlock
#print axioms split
#print axioms tailPair
#print axioms survive
#print axioms thick
end BOC.HeightVireo
