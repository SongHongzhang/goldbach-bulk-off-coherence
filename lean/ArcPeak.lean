import Mathlib

noncomputable section
namespace BOC.ArcPeak

theorem groupSign {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (ha : (∑ i ∈ s, |a i|) ≤ 1)
    (hb : ∀ i ∈ s, |b i| ≤ x) :
    0 ≤ x + ∑ i ∈ s, a i * b i := by
  have h : |∑ i ∈ s, a i * b i| ≤ x := calc
    _ ≤ ∑ i ∈ s, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |a i| * x := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _)
    _ ≤ x := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hx ha
  linarith [(abs_le.mp h).1]

abbrev P := Nat.Primes
def mass (f : ℕ → ℝ) (A : Finset P) : ℝ :=
  ∑ D ∈ A.powerset, (∏ r ∈ D, 1 / ((r.val : ℝ) - 1)) * f (∏ r ∈ D, r.val)

theorem replacePrime (f : ℕ → ℝ) (hf : Antitone f) (hn : ∀ k, 0 ≤ f k)
    (A : Finset P) (p q : P) (hp : p ∉ A) (hq : q ∉ A) (hle : p.val ≤ q.val) :
    mass f (insert q A) ≤ mass f (insert p A) := by
  unfold mass
  rw [Finset.sum_powerset_insert hq, Finset.sum_powerset_insert hp]
  refine add_le_add le_rfl (Finset.sum_le_sum fun D hD => ?_)
  have h1 : p ∉ D := fun h => hp (Finset.mem_powerset.mp hD h)
  have h2 : q ∉ D := fun h => hq (Finset.mem_powerset.mp hD h)
  have pos (r : P) : 0 < (r.val : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast r.property.one_lt)
  rw [Finset.prod_insert h2, Finset.prod_insert h2, Finset.prod_insert h1,
    Finset.prod_insert h1]
  have hu : 0 ≤ ∏ r ∈ D, 1 / ((r.val : ℝ) - 1) :=
    Finset.prod_nonneg fun r _ => (one_div_pos.mpr (pos r)).le
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hu)
    (hf (Nat.mul_le_mul_right _ hle)) (hn _) (mul_nonneg (one_div_pos.mpr (pos p)).le hu)
  exact one_div_le_one_div_of_le (pos p) (sub_le_sub (by exact_mod_cast hle) le_rfl)

theorem count (k : ℕ) (h : k ≤ 2) :
    (if k = 0 then (1 : ℝ) else 0) = 1 - k + (k : ℝ) * (k - 1 : ℝ) / 2 := by
  interval_cases k <;> norm_num

theorem remainder {Y v : ℝ} (hy : 0 < Y) (hv : v < Y) :
    1 / (Y-v) - 1/Y - v/Y^2 = v^2/(Y^2*(Y-v)) := by
  have h := sub_pos.mpr hv
  field_simp
  ring

theorem mainTerm (h c q l : ℝ) :
    2 * (2*h+q) - h + c - (2*h+q+c)*l =
    (3-2*l)*h + (2-l)*q + (1-l)*c := by ring

end BOC.ArcPeak
#print axioms BOC.ArcPeak.groupSign
#print axioms BOC.ArcPeak.replacePrime
#print axioms BOC.ArcPeak.count
#print axioms BOC.ArcPeak.remainder
#print axioms BOC.ArcPeak.mainTerm
