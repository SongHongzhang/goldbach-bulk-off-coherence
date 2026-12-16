import Mathlib

namespace BOC.AxisSlope

theorem slope {u v i j r s : ℤ} (h : r < s)
    (hi : u - r*i ≤ v - r*j) (hj : v - s*j ≤ u - s*i) : i ≤ j := by
  by_contra! he
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]

theorem chain (p q : ℕ → ℕ) (k a : ℕ)
    (hw : ∀ i < k, p i + a ≤ q i) (hs : ∀ i, i + 1 < k → q i ≤ p (i+1))
    (l : ℕ) (hl : ∀ i < k, q i ≤ l) : k * a ≤ l := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    have hh := ih (fun i hi => hw i (by omega))
      (fun i hi => hs i (by omega)) (p k) (by
        intro i hi
        have hq : ∀ j, i ≤ j → j < k → q i ≤ p (j+1) := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => intro h; exact hs i (by omega)
          | succ j _ h =>
            intro hlt
            have := h (by omega)
            have := hw (j+1) (by omega)
            have := hs (j+1) (by omega)
            omega
        have := hq (k-1) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this)
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right hh a).trans ((hw k (by omega)).trans (hl k (by omega)))

theorem pad (s a m : ℕ) : s + m - (a + m) = s - a := by omega

theorem bound {a d M D m u : ℕ} (ha : a < d) (hd : d ≤ D*m + M)
    (hm : m ≤ M) (hu : u = d - a) : a + u ≤ (D+1)*M := by
  have := Nat.mul_le_mul_left D hm
  rw [Nat.add_mul, one_mul]
  omega

theorem invertible {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (k : ℕ) (y : K)
    (h : x^k * y = 0) : y = 0 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)

theorem excluded {a e b l : ℕ} (hu : l ≤ a*e / b)
    (hb : 0 < b) : b*l ≤ a*e := by
  apply (Nat.mul_comm _ _).trans_le
  exact (Nat.le_div_iff_mul_le hb).mp hu

theorem gap {e b a l : ℕ} (h : e / b * a ≤ l) (hb : 0 < b) (ha : 0 < a) :
    e * a < b * (l + a) := by
  have he := Nat.mod_add_div e b
  have hm := Nat.mod_lt e hb
  have ht : e < b * (e / b + 1) := by rw [Nat.mul_add, mul_one]; omega
  have he' := Nat.mul_lt_mul_of_pos_right ht ha
  rw [mul_assoc b, Nat.add_mul, one_mul] at he'
  exact he'.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))

theorem scale {e b a l K M N m : ℕ}
    (h : e*a < b*(l+a)) (hm : m*N ≤ 2*e) (ha : M ≤ a)
    (hl : l ≤ K*M*N) (hn : 1 ≤ N) :
    m < 2*b*(K+1) := by
  have hw : l + a ≤ (K+1)*(N*a) := by
    have := Nat.mul_le_mul_left (K*N) ha
    have hu := Nat.mul_le_mul_right a hn
    nlinarith
  have h1 := h.trans_le (Nat.mul_le_mul_left b hw)
  have h2 := Nat.mul_le_mul_right a hm
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (N*a))
  nlinarith

#print axioms slope
#print axioms chain
#print axioms pad
#print axioms bound
#print axioms excluded
#print axioms invertible
#print axioms gap
#print axioms scale

end BOC.AxisSlope
