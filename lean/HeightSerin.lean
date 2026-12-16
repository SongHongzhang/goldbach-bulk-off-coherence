import Mathlib

namespace BOC.HeightSerin

open Finset

def base (S : Finset ℕ) := ∏ p ∈ S, p
def mark (S T : Finset ℕ) := ∑ p ∈ T, base (S.erase p)

theorem liftPlace {p a B : ℕ} (hp : p.Prime) (hb : p ∣ B) :
    p ∣ a^2+B ↔ p ∣ a := by
  rw [Nat.dvd_add_left hb]
  exact ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩

theorem liftOnce {p a B : ℕ} (hb : ¬ p^2 ∣ B) (ha : p ∣ a) :
    ¬ p^2 ∣ a^2+B := by
  rwa [Nat.dvd_add_right (pow_dvd_pow_of_dvd ha 2)]

theorem missing {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) {p : ℕ}
    (hp : Nat.Prime p) (hd : p ∣ base S) : p ∈ S := by
  obtain ⟨q,hq,h⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp h).symm ▸ hq

theorem visible {S T : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    (ht : T ⊆ S) {p : ℕ} (hp : p ∈ T) : ¬ p ∣ mark S T := by
  unfold mark
  rw [← add_sum_erase T _ hp]
  have hd : p ∣ ∑ q ∈ T.erase p, base (S.erase q) := by
    refine Finset.dvd_sum fun q hq => ?_
    have h : p ∈ S.erase q := mem_erase.mpr ⟨(mem_erase.mp hq).1.symm,ht hp⟩
    exact Finset.dvd_prod_of_mem (fun x : ℕ => x) h
  rw [Nat.dvd_add_left hd]
  intro h
  exact notMem_erase p S (missing (fun q hq => hS q (mem_erase.mp hq).2) (hS p (ht hp)) h)

theorem complementDivides (S T : Finset ℕ) : base (S \ T) ∣ mark S T := by
  refine Finset.dvd_sum fun q hq => ?_
  apply Finset.prod_dvd_prod_of_subset _ _ _
  intro p hp
  exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hp).2 (e.symm ▸ hq), (mem_sdiff.mp hp).1⟩

theorem exactPower {S T : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    (ht : T ⊆ S) (u N : ℕ) :
    Nat.gcd (u * base S ^ N) (u * mark S T ^ N) = u * base (S \ T) ^ N := by
  obtain ⟨a,ha⟩ := complementDivides S T
  have hb : base S = base (S \ T) * base T := (prod_sdiff ht).symm
  have hc : Nat.Coprime (base T) a := by
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    apply visible hS ht (missing (fun q hq => hS q (ht hq)) hp hd)
    rw [ha]
    exact dvd_mul_of_dvd_right hd' _
  rw [Nat.gcd_mul_left, hb, ha, mul_pow, mul_pow, Nat.gcd_mul_left,
    (Nat.Coprime.pow N N hc).gcd_eq_one, mul_one]

theorem secondTail (r k : ℝ) (_hr : 0 ≤ r) :
    4*r*max (k-r) 0 ≤ k^2 := by
  rcases le_total (k-r) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith [sq_nonneg (k-2*r)]

theorem coefficientSwap (p q x y : ℝ) (h : p*x=q*y) :
    (p+q)*(x*y)=q*(x+y)*y := by linear_combination y*h

#print axioms liftPlace
#print axioms liftOnce
#print axioms missing
#print axioms visible
#print axioms complementDivides
#print axioms exactPower
#print axioms secondTail
#print axioms coefficientSwap

end BOC.HeightSerin
