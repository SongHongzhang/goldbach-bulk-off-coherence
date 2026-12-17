import Mathlib

namespace BOC.HeightMexicanJay

theorem largeOrder (t k d L : ℤ) (ht : |t| ≤ L) (hk : |k| ≤ L)
    (hd : 2*L < d) (h : d ∣ t-k) : t=k := by
  obtain ⟨r,hr⟩ := h
  rw [abs_le] at ht hk
  rcases lt_trichotomy r 0 with a|a|a
  · have hneg : r ≤ -1 := by omega
    nlinarith
  · rw [a, mul_zero] at hr
    omega
  · have hpos : r ≥ 1 := by omega
    nlinarith

theorem orderClass (d p r : ℕ) (h : p=1+d*r) (hd : 0 < d) (hr : 0 < r) :
    1/(p:ℝ) ≤ 1/(d:ℝ) * (1/(r:ℝ)) := by
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (by omega : d*r ≤ p)

theorem powers (p : ℕ) (a : ZMod p) (d : ℕ) (h : a^d=1) (u v : ℕ)
    (hu : u=v+d) : a^u=a^v := by rw [hu, pow_add, h, mul_one]

theorem manyProducts {R : Type*} [CommMonoid R] (f : ℕ → R) (s : Finset ℕ)
    (d : ℕ) (h : ∀ i ∈ s, (f i)^d=1) : (∏ i ∈ s, f i)^d=1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one h

theorem complement (a b q g h : ℕ) (ha : a ∣ g) (hb : b ∣ h)
    (hg : g ∣ q) (hh : h ∣ q) (hq : a*b=q) (hc : Nat.Coprime g h) :
    g*h=q := by
  apply Nat.dvd_antisymm
  · exact hc.mul_dvd_of_dvd_of_dvd hg hh
  · rw [← hq]
    exact mul_dvd_mul ha hb

theorem takeAway (q r u v c H : ℝ) :
    c/H*((q-u)-(r-v))=c/H*(q-r)-c/H*(u-v) := by ring

#print axioms largeOrder
#print axioms orderClass
#print axioms powers
#print axioms manyProducts
#print axioms complement
#print axioms takeAway

end BOC.HeightMexicanJay
