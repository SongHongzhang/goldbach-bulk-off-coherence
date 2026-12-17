import Mathlib

namespace BOC.HeightRedwing

theorem interpolate {ι F : Type*} [DecidableEq ι] [Field F] (c : Finset ι → F)
    (d : ℕ) (z : ∀ s : Finset ι, s.card ≤ d → ∑ t ∈ s.powerset, c t = 0)
    (s : Finset ι) (hs : s.card ≤ d) : c s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h := z s hs
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_powerset.mpr (Finset.Subset.refl s))] at h
    · exact h
    · intro t ht hn
      have sub := Finset.mem_powerset.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨sub, hn⟩) ((Finset.card_le_card sub).trans hs)

theorem low (r a m : ℕ) (h : m+r ≤ 2*a) :
    r ≤ 2*a-m := by omega

theorem stack (n l j : ℤ) :
    2*(n-l+j)-(3*n-l)=2*j-n-l := by ring

theorem add (n l s a b c e : ℤ)
    (ha : 2*n-l-s ≤ a) (hb : 2*n-l-s ≤ b)
    (hw : a+b+c ≤ 4*(n-l)+2*(l-s)+e) :
    c ≤ e := by omega

theorem drop (h k d : ℕ) (hk : h < k) (hd : d ≤ h) :
    (k-(h-d))=(k-h)+d ∧ d < k-(h-d) := by omega

theorem levels (h d i : ℕ) (hd : d ≤ h) (hi : i ≤ d) :
    h-d ≤ h-d+i ∧ h-d+i ≤ h := by omega

theorem forced (n l k e : ℤ) (h : n+l+e+1 ≤ 2*k) :
    e+1 ≤ 2*k-n-l := by omega

theorem boundary (n l j e : ℤ) (hb : 2*j ≤ n+l)
    (he : 0 ≤ e) : 2*j-n-l ≤ e := by omega

theorem nonzero (a b : ℚ) (ha : a ≠ 0) (hb : b = 1) : b*a ≠ 0 := by
  rw [hb,one_mul]
  exact ha

#print axioms interpolate
#print axioms low
#print axioms stack
#print axioms add
#print axioms drop
#print axioms levels
#print axioms forced
#print axioms boundary
#print axioms nonzero

end BOC.HeightRedwing
