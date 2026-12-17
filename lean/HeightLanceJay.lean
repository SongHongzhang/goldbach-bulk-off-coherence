import Mathlib

namespace BOC.HeightLanceJay

theorem boxes (M T B : ℕ) (hm : 0 < M) (ht : 4*M*B ≤ T) (hp : 0 < T) :
    (2*(2*M*T*B)+1)^M < (T+1)^(2*M) := by
  rw [pow_mul]
  apply Nat.pow_lt_pow_left _ hm.ne'
  nlinarith [Nat.mul_le_mul_right T ht]

theorem boundedSum (M T B : ℕ) (v : Fin (2*M) → ℤ)
    (hv : ∀ i, |v i| ≤ (B:ℤ)) (x : Fin (2*M) → Fin (T+1)) :
    |∑ i, (x i).val * v i| ≤ ((2*M*T*B:ℕ):ℤ) := by
  calc
    _ ≤ ∑ i, |((x i).val:ℤ) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (2*M), (T:ℤ)*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((x i).val:ℤ))]
      exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (x i).isLt)
        (hv i) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

theorem smallRelation (M T B : ℕ) (hm : 0 < M) (ht : 4*M*B ≤ T) (hp : 0 < T)
    (v : Fin (2*M) → Fin M → ℤ) (hv : ∀ i j, |v i j| ≤ (B:ℤ)) :
    ∃ a : Fin (2*M) → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ (T:ℤ)) ∧
      ∀ j, ∑ i, a i * v i j = 0 := by
  let C := 2*M*T*B
  let S (x : Fin (2*M) → Fin (T+1)) (j : Fin M) := ∑ i, ((x i).val:ℤ) * v i j
  have g (x : Fin (2*M) → Fin (T+1)) (j : Fin M) : |S x j| ≤ (C:ℤ) :=
    boundedSum M T B (fun i => v i j) (fun i => hv i j) x
  let f (x : Fin (2*M) → Fin (T+1)) (j : Fin M) : Fin (2*C+1) :=
    ⟨(S x j+C).toNat, by have := abs_le.mp (g x j); omega⟩
  obtain ⟨x,y,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact boxes M T B hm ht hp)
  refine ⟨fun i => ((x i).val:ℤ) - (y i).val, ?_, ?_, ?_⟩
  · intro p
    apply h
    funext i
    apply Fin.ext
    have q := congrFun p i
    change ((x i).val:ℤ) - (y i).val = 0 at q
    omega
  · intro i
    change |((x i).val:ℤ) - (y i).val| ≤ (T:ℤ)
    rw [abs_le]
    have hx := (x i).isLt
    have hy := (y i).isLt
    omega
  · intro j
    simp only [sub_mul, Finset.sum_sub_distrib]
    change S x j - S y j = 0
    have q := congrArg Fin.val (congrFun e j)
    change (S x j+C).toNat = (S y j+C).toNat at q
    have hx := abs_le.mp (g x j)
    have hy := abs_le.mp (g y j)
    omega

theorem dominate (a b E : ℝ) (h : |b| ≤ E) (g : 2*E ≤ |a|) :
    |a|/2 ≤ |a+b| := by
  have p := abs_add_le (a+b) (-b)
  rw [add_neg_cancel_right, abs_neg] at p
  linarith

theorem cost (X M D L : ℝ) (hx : 0 < X) (hm : 0 < M)
    (hd : 0 < D) (hl : 0 < L) :
    X*(X/D)*(X/(M*D^2))/(X^2*L) = X/(M*L*D^3) := by
  field_simp

#print axioms boxes
#print axioms boundedSum
#print axioms smallRelation
#print axioms dominate
#print axioms cost

end BOC.HeightLanceJay
