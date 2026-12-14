import Mathlib

namespace BOC.APModel

open Finset

theorem traceContradiction {ι : Type*} (s : Finset ι) (curv : ι → ℝ)
    {m lam K : ℝ} (hd : 3*m/8 ≤ (s.card:ℝ)) (hm : 0 < m)
    (hl : 0 < lam) (hk : 0 < K)
    (hmax : ∀ i ∈ s, 8*lam*K/m ≤ curv i)
    (htr : ∑ i ∈ s, curv i ≤ 2*lam*K) : False := by
  have h := (sum_le_sum hmax).trans htr
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hm] at h
  nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 8*lam*K),
    show 0 < m*lam*K by positivity]

theorem variance {a b l : ℝ} (hl : 0 ≤ l) : l*(a-b^2) ≤ l*a := by
  nlinarith [mul_nonneg hl (sq_nonneg b)]

theorem stage {u v r m lam K : ℝ} (hm : 0 < m)
    (hl : 0 < lam) (hk : 0 < K) (hr : r ≤ m)
    (hmin : u-4*lam*K/m*r ≤ v) :
    u ≤ v+4*lam*K := by
  have h := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*lam*K/m)
  rw [div_mul_cancel₀ _ hm.ne'] at h
  linarith

theorem endpoint {A a x : ℝ} (h : x = A ∨ x = -a) :
    x^2 = (A-a)*x+A*a := by rcases h with rfl | rfl <;> ring

theorem energy {ι : Type*} (s : Finset ι) {A a : ℝ} (x : ι → ℝ)
    (h : ∀ i ∈ s, x i = A ∨ x i = -a) :
    ∑ i ∈ s, (x i)^2 = (A-a)*(∑ i ∈ s, x i)+(s.card:ℝ)*A*a := by
  calc
    _ = ∑ i ∈ s, ((A-a)*x i+A*a) := sum_congr rfl fun i hi => endpoint (h i hi)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_assoc]

theorem frequency {ι : Type*} (s : Finset ι) {A a : ℝ} (x : ι → ℝ)
    (h : ∀ i ∈ s, x i = A ∨ x i = -a) :
    ((s.filter (fun i => x i = A)).card:ℝ)*(A+a) =
      (s.card:ℝ)*a + ∑ i ∈ s, x i := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  have he : (s.card:ℝ)*a = ∑ _i ∈ s, a := by rw [sum_const, nsmul_eq_mul]
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  split
  next hx => rw [hx, add_comm]
  next hx => rw [(h i hi).resolve_left hx, add_neg_cancel]

theorem fits {A H N B : ℝ} (ha : 0 ≤ A) (hn : 0 ≤ N) (hb : 0 ≤ B)
    (hs : A*Real.sqrt B ≤ H^3) :
    A*min N B ≤ H^3*Real.sqrt N := by
  have h : min N B ≤ Real.sqrt B*Real.sqrt N := by
    rw [← Real.sqrt_mul hb]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hn hb) hb
  calc
    _ ≤ A*(Real.sqrt B*Real.sqrt N) := mul_le_mul_of_nonneg_left h ha
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)

end BOC.APModel
#print axioms BOC.APModel.traceContradiction
#print axioms BOC.APModel.variance
#print axioms BOC.APModel.stage
#print axioms BOC.APModel.endpoint
#print axioms BOC.APModel.energy
#print axioms BOC.APModel.frequency
#print axioms BOC.APModel.fits
