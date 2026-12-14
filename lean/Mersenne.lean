import Mathlib

noncomputable section
namespace BOC.Mersenne
open Finset

theorem project {K : ℕ} (z : ℂ) (h : z^K = 1) :
    (∑ i ∈ range K, z^i) = if z = 1 then (K : ℂ) else 0 := by
  split
  next he => simp [he]
  next he =>
    have hh := geom_sum_mul z K
    rw [h, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr he)

theorem symmetric {h : ℕ} {z : ℂ} (hk : z^(2*h+1) = 1) :
    (∑ i ∈ range (2*h+1), z^i / z^h) =
      if z = 1 then ((2*h+1 : ℕ) : ℂ) else 0 := by
  rw [← sum_div, project z hk]
  split
  next he => simp [he]
  next => exact zero_div _

theorem oddPower {a b j : ℕ} (ha : Odd a) (h : a = 2^j*b) : j = 0 := by
  by_contra hj
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [ht, pow_succ] at h
  have he : Even a := ⟨2^t*b, by rw [h]; ring⟩
  exact (Nat.not_even_iff_odd.mpr ha) he

theorem valuation {a b i j : ℕ} (ha : Odd a) (hb : Odd b)
    (h : 2^i*a = 2^j*b) : i = j ∧ a = b := by
  have hl (x y p q : ℕ) (hx : Odd x) (hxy : 2^p*x = 2^q*y) (hp : p ≤ q) :
      p = q := by
    have hh : x = 2^(q-p)*y := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^p)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hp, hxy]
    have := oddPower hx hh
    omega
  have hi : i = j := by
    rcases le_total i j with hle|hle
    · exact hl _ _ _ _ ha h hle
    · exact (hl _ _ _ _ hb h.symm hle).symm
  subst j
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) h⟩

theorem onlyEnd {a b l i j : ℕ} (ha : Odd a) (hb : Odd b) (hl : Odd l)
    (hc : a.Coprime b) (he : 2^j*l*b=2^i*a) : i=j ∧ b=1 ∧ a=l := by
  rw [mul_assoc] at he
  obtain ⟨e,f⟩ := valuation (hl.mul hb) ha he
  have hb1 := hc.gcd_eq_one
  rw [← f, Nat.gcd_comm, Nat.gcd_mul_left_right] at hb1
  exact ⟨e.symm,hb1,by simpa [hb1] using f.symm⟩

theorem noWrap {x y D : ℕ} (hx : x < D) (hy : y < D)
    (h : x ≡ y [MOD D]) : x = y := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem tail {ι : Type*} (s : Finset ι) (w f : ι → ℂ) (z : ℂ) (M : ℝ)
    (hf : ∀ i ∈ s, ‖f i-z‖ ≤ M) :
    ‖(∑ i ∈ s, w i*f i) - (∑ i ∈ s, w i)*z‖ ≤ (∑ i ∈ s, ‖w i‖)*M := by
  rw [sum_mul, ← sum_sub_distrib, sum_mul]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)

end BOC.Mersenne
#print axioms BOC.Mersenne.project
#print axioms BOC.Mersenne.symmetric
#print axioms BOC.Mersenne.oddPower
#print axioms BOC.Mersenne.valuation
#print axioms BOC.Mersenne.onlyEnd
#print axioms BOC.Mersenne.noWrap
#print axioms BOC.Mersenne.tail
