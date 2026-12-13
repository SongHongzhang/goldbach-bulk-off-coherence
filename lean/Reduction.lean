import Mathlib

noncomputable section
namespace BOC

open Filter

def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (length n), (f (n - 2^(j+1)) + f (n + 2^(j+1)))) /
    (2 * (length n : ℝ))

def pairs (n m : ℕ) : ℕ :=
  ((Finset.range (n+1)).filter fun k =>
    k ≤ m ∧ m-k ≤ n ∧ Nat.Prime k ∧ Nat.Prime (m-k) ∧
    n < k^3 ∧ n < (m-k)^3).card

def series (m : ℕ) : ℝ :=
  2 * (∏' p : Nat.Primes, if 2 < p.val then 1 - 1 / ((p.val:ℝ)-1)^2 else 1) *
    ∏ p ∈ m.primeFactors, if 2 < p then ((p:ℝ)-1) / ((p:ℝ)-2) else 1

def main (n m : ℕ) : ℝ := (n:ℝ) * series m

def count (n m : ℕ) : ℝ := Real.log (n:ℝ)^2 * (pairs n m : ℝ)

def defect (n m : ℕ) : ℝ := count n m - main n m

theorem avg_sub (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun m => f m - g m) = avg n f - avg n g := by
  unfold avg
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem avg_upper (n : ℕ) (f g : ℕ → ℝ) (δ : ℝ)
    (h : ∀ j < length n, f (n - 2^(j+1)) ≤ g (n - 2^(j+1)) + δ ∧
      f (n + 2^(j+1)) ≤ g (n + 2^(j+1)) + δ) :
    avg n f ≤ avg n g + δ := by
  have hL : 0 < length n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn : 0 < 2 * (length n : ℝ) := by positivity
  unfold avg
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  have hδ : δ * (2 * (length n : ℝ)) = ∑ _j ∈ Finset.range (length n), 2*δ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hδ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hm, hp⟩ := h j (Finset.mem_range.mp hj)
  linarith

def budget (η : ℝ) (n : ℕ) := η * (n:ℝ) / 5

def ArithmeticGoal (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    -(n:ℝ)/1152 + η*n ≤ defect n n - avg n (defect n)

def CountError (η : ℝ) (R : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    count n n - budget η n ≤ R n n ∧
    ∀ j < length n, R n (n - 2^(j+1)) ≤ count n (n - 2^(j+1)) + budget η n ∧
      R n (n + 2^(j+1)) ≤ count n (n + 2^(j+1)) + budget η n

def MajorError (η : ℝ) (M : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    M n n ≤ main n n + budget η n ∧
    avg n (main n) - budget η n ≤ avg n (M n)

def ClipError (η : ℝ) (R M : ℕ → ℕ → ℝ) (J : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    R n n - avg n (R n) - (M n n - avg n (M n)) - budget η n ≤ J n

theorem assemble (η : ℝ) (R M : ℕ → ℕ → ℝ) (J : ℕ → ℝ)
    (ha : ArithmeticGoal η) (hr : CountError η R) (hm : MajorError η M)
    (hj : ClipError η R M J) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ J n := by
  apply eventually_atTop.1
  filter_upwards [ha, hr, hm, hj] with n a r m j
  intro h
  obtain ⟨hn, hs⟩ := r h
  obtain ⟨hm₁, hm₂⟩ := m h
  have hA := avg_upper n (R n) (count n) (budget η n) hs
  have hd : avg n (defect n) = avg n (count n) - avg n (main n) :=
    avg_sub n (count n) (main n)
  have he := a h
  rw [hd, defect] at he
  have hl := j h
  unfold budget at hn hm₁ hm₂ hA hl
  linarith

def eligible (n m : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k =>
    k ≤ m ∧ m-k ≤ n ∧ Nat.Prime k ∧ Nat.Prime (m-k) ∧
    n < k^3 ∧ n < (m-k)^3

def weighted (n m : ℕ) : ℝ :=
  ∑ k ∈ eligible n m, Real.log (k:ℝ) * Real.log ((m-k:ℕ):ℝ)

def cutoff (n : ℕ) : ℝ := max 1 ((n:ℝ) / Real.log (n:ℝ)^3)

def interior (n : ℕ) : Finset ℕ :=
  (eligible n n).filter fun k => cutoff n ≤ (k:ℝ) ∧ cutoff n ≤ ((n-k:ℕ):ℝ)

def innerCount (n : ℕ) : ℝ := Real.log (cutoff n)^2 * ((interior n).card:ℝ)

theorem log_nonneg_of_prime (k : ℕ) (hk : Nat.Prime k) : 0 ≤ Real.log (k:ℝ) :=
  Real.log_nonneg (by exact_mod_cast hk.one_lt.le)

theorem weighted_upper (n m : ℕ) : weighted n m ≤ count n m := by
  have eq : count n m = ∑ _k ∈ eligible n m, Real.log (n:ℝ)^2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [eq]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hkn, _, hmn, hp, hq, _⟩ := Finset.mem_filter.mp hk
  have h1 : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hkn)
  have h2 : ((m-k:ℕ):ℝ) ≤ n := by exact_mod_cast hmn
  have hu := Real.log_le_log (by exact_mod_cast hp.pos) h1
  have hv := Real.log_le_log (by exact_mod_cast hq.pos) h2
  rw [sq]
  exact mul_le_mul hu hv (log_nonneg_of_prime _ hq) ((log_nonneg_of_prime _ hp).trans hu)

theorem weighted_lower (n : ℕ) : innerCount n ≤ weighted n n := by
  have eq : innerCount n = ∑ _k ∈ interior n, Real.log (cutoff n)^2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [eq]
  have hc : 1 ≤ cutoff n := le_max_left _ _
  have hl := Real.log_nonneg hc
  calc
    _ ≤ ∑ k ∈ interior n, Real.log (k:ℝ) * Real.log ((n-k:ℕ):ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨_, hk₁, hk₂⟩ := Finset.mem_filter.mp hk
      have hp : 0 < cutoff n := by linarith
      have h := Real.log_le_log hp hk₁
      rw [sq]
      exact mul_le_mul h (Real.log_le_log hp hk₂) hl (hl.trans h)
    _ ≤ weighted n n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro k hk _
      obtain ⟨_, _, _, hp, hq, _⟩ := Finset.mem_filter.mp hk
      exact mul_nonneg (log_nonneg_of_prime _ hp) (log_nonneg_of_prime _ hq)

def InteriorGoal (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    -(n:ℝ)/1152 + η*n ≤ innerCount n - main n n - avg n (defect n)

theorem assemble_inner (η : ℝ) (hη : 0 < η) (M : ℕ → ℕ → ℝ) (J : ℕ → ℝ)
    (ha : InteriorGoal η) (hm : MajorError η M) (hj : ClipError η weighted M J) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ J n := by
  apply eventually_atTop.1
  filter_upwards [ha, hm, hj] with n a m j
  intro h
  obtain ⟨hm₁, hm₂⟩ := m h
  have hA := avg_upper n (weighted n) (count n) 0 (fun _ _ => by
    simp only [add_zero]
    exact ⟨weighted_upper _ _, weighted_upper _ _⟩)
  have hd : avg n (defect n) = avg n (count n) - avg n (main n) :=
    avg_sub n (count n) (main n)
  have he := a h
  rw [hd] at he
  have hl := j h
  unfold budget at hm₁ hm₂ hl
  linarith [weighted_lower n, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]

end BOC
#print axioms BOC.weighted_upper
#print axioms BOC.weighted_lower
#print axioms BOC.assemble_inner
#print axioms BOC.avg_sub
#print axioms BOC.avg_upper
#print axioms BOC.assemble
