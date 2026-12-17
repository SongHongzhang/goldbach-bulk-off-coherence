import Mathlib

namespace BOC.HeightSpottedJay

theorem strip (p a b u v j : ℕ) (hp : 1 < p)
    (hab : b < 2*a) (hu : a=u*p^j) (hv : b=u*p^v)
    (h : j ≤ v) : a=b := by
  by_contra ne
  have h1 : j < v := lt_of_le_of_ne h (by intro e; rw [hu,hv,e] at ne; contradiction)
  have he := Nat.pow_le_pow_right (by omega : 0 < p) (show j+1 ≤ v by omega)
  change p^(j+1) ≤ p^v at he
  rw [pow_succ] at he
  have h2 := Nat.mul_le_mul_left u he
  rw [← mul_assoc, ← hu, ← hv] at h2
  nlinarith

theorem failure (p N m : ℝ) (hp : 1 < p)
    (hm : p*m ≤ 1/N) :
    1/p+m ≤ (1+1/N)/p := by
  rw [le_div_iff₀ (by linarith : 0 < p), add_mul, div_mul_cancel₀ _ (by linarith)]
  linarith

theorem unionBound (p : ℝ) (n r s : ℕ) (hp : 0 < p) (e : ℝ) :
    p^n*((1+e)/p)^(n+r+s) =
    (1+e)^(n+r+s)/p^(r+s) := by
  rw [div_pow, add_assoc, pow_add p]
  field_simp

theorem batch (p k H T : ℝ) (hp : 0 < p) (hh : 0 < H)
    (h : H ≤ p*T) : k/p ≤ k*T/H ∨ k < 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · exact Or.inr hk
  left
  rw [div_le_div_iff₀ hp hh]
  nlinarith [mul_le_mul_of_nonneg_left h hk]

theorem inactive (v g b t : ℤ) (he : 2 ∣ v) (hg : ¬2 ∣ g)
    (h : v=g*b) : 2 ∣ b*t := by
  have p : Prime (2:ℤ) := by norm_num
  rw [h] at he
  exact dvd_mul_of_dvd_left ((p.dvd_or_dvd he).resolve_left hg) _

theorem columns {r m : ℕ} (a : Matrix (Fin r) (Fin m) (ZMod 2))
    (h : a.rank = r) : r ≤ m := by
  simpa [h] using a.rank_le_card_width

#print axioms strip
#print axioms failure
#print axioms unionBound
#print axioms batch
#print axioms inactive
#print axioms columns

end BOC.HeightSpottedJay
