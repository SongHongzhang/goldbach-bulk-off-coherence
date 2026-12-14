import Mathlib

noncomputable section
namespace BOC.RoughPair
open Finset

theorem two {x z : ℕ} (hx : 2 ≤ x) (hn : ¬ x.Prime)
    (hz : z ≤ x.minFac) (h : x < z^3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ p ∧ p ≤ q ∧ p*q = x := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hlt := (Nat.not_prime_iff_minFac_lt hx).mp hn
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  have h2 : 2 ≤ q := by
    by_contra! hg
    interval_cases q <;> simp at hq <;> omega
  have hqx : q ∣ x := ⟨x.minFac, by rw [mul_comm]; exact hq⟩
  have he := Nat.minFac_le_of_dvd h2 hqx
  refine ⟨x.minFac,q,hp,?_,hz,he,hq.symm⟩
  by_contra hh
  obtain ⟨a,had,ha,haq⟩ := Nat.exists_dvd_of_not_prime2 h2 hh
  obtain ⟨b,hb⟩ := had
  have hb2 : 2 ≤ b := by
    by_contra! hg
    interval_cases b <;> simp at hb <;> omega
  have ha' := hz.trans (Nat.minFac_le_of_dvd ha ((show a ∣ q from ⟨b,hb⟩).trans hqx))
  have hb' := hz.trans (Nat.minFac_le_of_dvd hb2 ((show b ∣ q from
    ⟨a,by rw [mul_comm]; exact hb⟩).trans hqx))
  apply h.not_ge
  calc
    z^3 = z*(z*z) := by ring
    _ ≤ x.minFac*(a*b) := Nat.mul_le_mul hz (Nat.mul_le_mul ha' hb')
    _ = x := by rw [← hb,← hq]

theorem residue {p q y v : ℕ} (he : p*q+y=v) : p ∣ v ↔ p ∣ y := by
  rw [← he]
  exact (Nat.dvd_add_iff_right (dvd_mul_right p q)).symm

theorem envelope {ι : Type*} (S : Finset ι) (P T : ι → ℝ) (f : ι → ι)
    (hp : ∀ i, 0 ≤ P i) (ht : ∀ i, 0 ≤ T i)
    (hs : ∑ i ∈ S, P i * T (f i) = ∑ i ∈ S, T i * P (f i)) :
    let C := P + T
    let d := (∑ i ∈ S, C i * C (f i)) - ∑ i ∈ S, P i * P (f i)
    0 ≤ d ∧ d ≤ 2 * ∑ i ∈ S, T i * C (f i) := by
  dsimp only [Pi.add_apply]
  simp only [add_mul, mul_add, sum_add_distrib]
  have ha := sum_nonneg (s := S) (fun i _ => mul_nonneg (ht i) (hp (f i)))
  have hb := sum_nonneg (s := S) (fun i _ => mul_nonneg (ht i) (ht (f i)))
  constructor <;> linarith

theorem signed {ι : Type*} (S : Finset ι) (f g w : ι → ℝ)
    {a b e u : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (h1 : ∑ i ∈ S, w i = 1)
    (h : ∀ i ∈ S, f i - e ≤ g i) (hb : b ≤ a + u) :
    b - (∑ i ∈ S, w i*g i) - u - e ≤ a - ∑ i ∈ S, w i*f i := by
  have ht := sum_le_sum (s := S) (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul] at ht
  linarith

theorem split {W B d U L r e : ℝ} (hc : 0 ≤ B*d)
    (hu : W ≤ U) (hk : W ≤ L ∨ B*d*U ≤ r) (hr : -e ≤ r) :
    B*d*W - r ≤ max 0 (B*d*L + e) := by
  rcases hk with h | h
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_left h hc])
  · exact le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_left hu hc])

theorem transfer {J G D c a ε η : ℝ} (hb : -ε+η ≤ G)
    (h : G + D - c - a ≤ J) (he : c - D + a ≤ η) : -ε ≤ J := by
  linarith

end BOC.RoughPair
#print axioms BOC.RoughPair.two
#print axioms BOC.RoughPair.residue
#print axioms BOC.RoughPair.envelope
#print axioms BOC.RoughPair.signed
#print axioms BOC.RoughPair.split
#print axioms BOC.RoughPair.transfer
