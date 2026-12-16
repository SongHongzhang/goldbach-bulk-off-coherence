import Mathlib

namespace BOC.HeightAkepa
open Finset

theorem phiProduct :
    (2*4*6*10*12*16*18*30*36*40*60*72*96*108*150*240*256*330 : ℕ) =
    9761888869657922764800000000 := by decide

theorem localFactor (p : ℝ) : (1-1/p)^2 ≥ 1-2/p := by
  have e : 2/p = 2*(1/p) := by ring
  rw [e]
  nlinarith [sq_nonneg (1/p)]

theorem sieve (R G N : ℝ) (hr : 0 < R)
    (hl : R^2*(G/2) ≤ 14*N*R) : R*G ≤ 28*N := by
  apply le_of_mul_le_mul_right _ hr
  nlinarith

theorem budget :
    (7168:ℚ)*200000000/9761888869657922764800000000 <
    3/(8*5^11*Nat.factorial 11) := by norm_num [Nat.factorial]

theorem tail (L T k : ℝ) (ht : 0 ≤ T)
    (hk : k ≤ 200000000)
    (hl : L ≤ 7168*k/9761888869657922764800000000*T) :
    L ≤ 3/(8*5^11*(Nat.factorial 11:ℝ))*T := by
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ ht)
  have e : (7168:ℝ)*200000000/9761888869657922764800000000 <
      3/(8*5^11*(Nat.factorial 11:ℝ)) := by norm_num [Nat.factorial]
  linarith

theorem mean (u v c L : ℝ) (h : c ≤ u*v + L) (hl : L ≤ c/2)
    (hv : 0 < v) : c/(2*v) ≤ u := by
  rw [div_le_iff₀ (by positivity : 0 < 2*v)]
  linarith

theorem allSteps (F : ℕ → ℝ) (P : ℕ → Prop) (K : ℝ) (N : ℕ)
    (h : ∀ c : ℝ, ∃ n, P n ∧ F n + K*(n:ℝ) < c) :
    ∃ n, P n ∧ N < n ∧ ∀ m < n, P m →
      F n - F m < -K*((n:ℝ)-(m:ℝ)) := by
  classical
  let G := fun n : ℕ => F n + K*(n:ℝ)
  obtain ⟨c,hc⟩ := ((Set.finite_Iic N).image G).bddBelow
  have hb : ∃ n, P n ∧ G n < c := h c
  let n := Nat.find hb
  obtain ⟨hp, lt⟩ : P n ∧ G n < c := Nat.find_spec hb
  refine ⟨n,hp,?_,?_⟩
  · by_contra! hn
    exact not_le_of_gt lt (hc (Set.mem_image_of_mem G hn))
  · intro m hm hpm
    have hmn : G n < G m := lt.trans_le (le_of_not_gt fun e =>
      Nat.find_min hb hm ⟨hpm,e⟩)
    dsimp [G] at hmn
    linarith

#print axioms phiProduct
#print axioms localFactor
#print axioms sieve
#print axioms budget
#print axioms tail
#print axioms mean
#print axioms allSteps

end BOC.HeightAkepa
