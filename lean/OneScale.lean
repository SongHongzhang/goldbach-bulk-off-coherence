import Mathlib

open Finset Real
noncomputable section
namespace BOC.OneScale

/-- Increment of C/S plus the probability of a random divisor above the cutoff. -/
theorem change {p C S W B T J : ℝ} (hp : 2 < p) (hS : 0 < S) (hW : 0 < W)
    (h : S = W*B) :
    C/(S*((p-1)/(p-2))) + (T+J/(p*W)) - (C/S+T) =
      ((1-1/p)*B*J-C)/((p-1)*S) := by
  have h₁ : 0 < p-1 := by linarith
  have h₂ : 0 < p-2 := by linarith
  have h₃ : 0 < p := by linarith
  have hb : 0 < B := pos_of_mul_pos_right (h ▸ hS : 0 < W*B) hW.le
  rw [h]
  field_simp
  ring

/-- Either remove q, or replace it with p. -/
theorem swap {a u v c x y : ℝ} (hu : 0 < u) (huv : u ≤ v) (hxy : x ≤ y) :
    a ≤ a+(y-c)/v ∨ a+(x-c)/u ≤ a+(y-c)/v := by
  have hv := hu.trans_le huv
  rcases le_total c y with h|h
  · exact .inl (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) hv.le))
  · right
    apply add_le_add_right
    rw [div_le_div_iff₀ hu hv]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr huv),
      mul_nonneg (sub_nonneg.mpr hxy) hv.le]

def Prefix (S A : Finset ℕ) : Prop :=
  ∀ q ∈ A, ∀ p ∈ S, p < q → p ∈ A

/-- Descent by total rank. Costs need not have any monotonicity except
for the remove-or-replace comparison at a common smaller set. -/
theorem initial (S : Finset ℕ) (f : Finset ℕ → ℝ)
    (move : ∀ R ⊆ S, ∀ p ∈ S, ∀ q ∈ S, p ∉ R → q ∉ R → p < q →
        f R ≤ f (insert q R) ∨ f (insert p R) ≤ f (insert q R))
    (T : Finset ℕ) (ht : T ⊆ S) :
    ∃ A ⊆ S, Prefix S A ∧ f A ≤ f T := by
  suffices h : ∀ n : ℕ, ∀ B ⊆ S, (∑ i ∈ B, (i+1)) < n →
      ∃ A ⊆ S, Prefix S A ∧ f A ≤ f B from h _ T ht (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun B _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro B hB hr
    by_cases h : Prefix S B
    · exact ⟨B,hB,h,le_rfl⟩
    unfold Prefix at h
    push Not at h
    obtain ⟨q,hq,p,hp,hpq,hpn⟩ := h
    let R := B.erase q
    have hR : R ⊆ S := (erase_subset _ _).trans hB
    have hrq : q ∉ R := notMem_erase _ _
    have hrp : p ∉ R := fun h => hpn (mem_of_mem_erase h)
    have he : insert q R = B := insert_erase hq
    have hsum : (∑ i ∈ R, (i+1)) + (q+1) = ∑ i ∈ B, (i+1) :=
      sum_erase_add B (fun i => i+1) hq
    have hc := move R hR p hp q (hB hq) hrp hrq hpq
    rw [he] at hc
    rcases hc with hu|hu
    · obtain ⟨A,ha,hf,hm⟩ := ih R hR (by omega)
      exact ⟨A,ha,hf,hm.trans hu⟩
    · obtain ⟨A,ha,hf,hm⟩ := ih (insert p R) (insert_subset hp hR)
        (by rw [sum_insert hrp]; omega)
      exact ⟨A,ha,hf,hm.trans hu⟩

theorem crossing {N j : ℕ} {f Z g : ℕ → ℝ} {C : ℝ} (hj : j ≤ N)
    (step : ∀ i < N, f (i+1) = f i + (Z i - C)/g i)
    (pos : ∀ i < N, 0 < g i) (before : ∀ i < j, Z i ≤ C)
    (after : ∀ i, j ≤ i → i < N → C ≤ Z i) : ∀ i ≤ N, f j ≤ f i := by
  intro i hi
  rcases le_total i j with h|h
  · suffices ht : ∀ r, i ≤ r → r ≤ j → f r ≤ f i from ht j h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hh
      have hr : r < j := hh
      have hn := hr.trans_le hj
      rw [step r hn]
      exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (before r hr)) (pos r hn).le)).trans (ih hr.le)
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      have hn : i < N := hi
      rw [step i hn]
      exact (ih hn.le).trans (le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr (after i h hn)) (pos i hn).le))

theorem scale {u : ℝ} : exp (-u) * (1+u) ≤ 1 := by
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm]
  exact add_one_le_exp _

end BOC.OneScale

#print axioms BOC.OneScale.change
#print axioms BOC.OneScale.swap
#print axioms BOC.OneScale.initial
#print axioms BOC.OneScale.crossing
#print axioms BOC.OneScale.scale
