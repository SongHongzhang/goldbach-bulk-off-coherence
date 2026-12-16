import Mathlib

namespace BOC.HeightThin

theorem shared {p w u q : ℤ} (h : p ∣ w-q) (g : p ∣ u-q) :
    p ∣ w-u := by simpa using dvd_sub h g

theorem onePrime {p r x : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hd : p ∣ x) (he : r ∣ x) (hx : 0 < x) (hl : x < p*r) : p=r := by
  by_contra h
  exact (not_le.mpr hl) (Nat.le_of_dvd hx
    (((Nat.coprime_primes hp hr).mpr h).mul_dvd_of_dvd_of_dvd hd he))

theorem twoHits {a b c Y d : ℕ} (ha : Y ≤ a) (hb : Y ≤ b) (hc : Y ≤ c)
    (hd : a*b*c ∣ d) (hn : 0 < d) (ht : d < Y^3) : False := by
  apply (not_le.mpr ht)
  rw [pow_succ, sq]
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) (Nat.le_of_dvd hn hd)

theorem oneBit (x : ℝ) (h : x=0 ∨ x=1) :
    (1+x)⁻¹ = 1-x/2 := by rcases h with h|h <;> norm_num [h]

theorem overlap (a b : ℝ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (1+a)⁻¹*(1+b)⁻¹ = 1-(a+b)/2+a*b/4 := by
  rw [oneBit a ha, oneBit b hb]
  ring

theorem common (a b : ℝ) :
    a-b=a*(1-b)-(1-a)*b := by ring

theorem delta {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, (a i * (1-b i) - (1-a i) * b i) =
    ∑ i ∈ s, a i - ∑ i ∈ s, b i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (common _ _).symm

theorem mask (j f b t d a e : ℝ) (h : j=b*t-a+e) (g : t=d-f) :
    j=b*d-a-b*f+e := by rw [h,g]; ring

theorem single (p : ℕ) (x : ℕ) (hx : x < p) :
    (p ∣ x) ↔ x=0 := by
  constructor
  · intro h
    by_contra hx0
    exact (not_le.mpr hx) (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) h)
  · rintro rfl
    exact dvd_zero _

#print axioms shared
#print axioms onePrime
#print axioms twoHits
#print axioms oneBit
#print axioms overlap
#print axioms common
#print axioms delta
#print axioms mask
#print axioms single
end BOC.HeightThin
