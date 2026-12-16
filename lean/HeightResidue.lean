import Mathlib

namespace BOC.HeightResidue

theorem localSplit {d p l b a : ℤ} (hd : d = p*l) (h : p ∣ a-b*l) :
    d ∣ l*(a-b*l) := by
  rw [hd, mul_comm p]
  exact mul_dvd_mul_left _ h

theorem crt {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ℤ) (v k : ι → ℤ)
    (h : ∀ i ∈ s, k i ∣ r-v i)
    (f : ι → ℤ) (hf : ∀ i ∈ s,
      k i ∣ f i - v i ∧ ∀ j ∈ s, j ≠ i → k i ∣ f j) :
    ∀ i ∈ s, k i ∣ r - ∑ j ∈ s, f j := by
  intro i hi
  rw [← Finset.add_sum_erase s f hi]
  have e : k i ∣ ∑ j ∈ s.erase i, f j := by
    exact Finset.dvd_sum fun j hj =>
      (hf i hi).2 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  have a := dvd_sub (dvd_sub (h i hi) (hf i hi).1) e
  convert a using 1
  ring

theorem rounded (k y z e : ℝ) (hp : 0 < z)
    (h : |k*y-e| ≤ 1) :
    |e/z-k| ≤ (1+|k| * |y-z|)/z := by
  rw [show e/z-k=(e-k*z)/z by field_simp, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  calc
    _ = |-(k*y-e)+k*(y-z)| := by congr 1; ring
    _ ≤ |-(k*y-e)|+|k*(y-z)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_mul]; gcongr

theorem unique (a b : ℤ) (x : ℝ)
    (ha : |x-a| < 1/2) (hb : |x-b| < 1/2) : a=b := by
  obtain ⟨ha1,ha2⟩ := abs_lt.mp ha
  obtain ⟨hb1,hb2⟩ := abs_lt.mp hb
  have h : a < b+1 := by exact_mod_cast (show (a:ℝ) < b+1 by linarith)
  have k : b < a+1 := by exact_mod_cast (show (b:ℝ) < a+1 by linarith)
  omega

theorem lift (u v w e : ℝ) (hu : |u-w| ≤ e)
    (hv : |v-2*w| ≤ e) : |v-2*u| ≤ 3*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem start (u w e : ℝ) (hw : |w| ≤ 1/4)
    (he : e < 1/6) (hu : |u-w| ≤ e) : |u| < 1/2 := by
  rw [abs_le] at hw hu
  rw [abs_lt]
  constructor <;> linarith

theorem transfer (C M J v e : ℝ)
    (h : |v-C| ≤ e) (g : |J-(C-M)| ≤ e)
    (a : M-1/1152+2*e ≤ v) : -1/1152 ≤ J := by
  rw [abs_le] at h g
  linarith

theorem noWrap (a x : ℝ) (j : ℤ) (ha : |a| ≤ 1/2)
    (hx : |x| ≤ 5/16) (h : |a-x-j| ≤ 1/32) : |a-x| ≤ 1/32 := by
  rw [abs_le] at ha hx h
  have hl : -1 < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have hu : j < 1 := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  have hz : j=0 := by omega
  simp only [hz, Int.cast_zero, sub_zero] at h
  exact abs_le.mpr h

theorem inside (a x : ℝ) (ha : |a| < 1/8) (h : |a-x| ≤ 1/32) :
    |2*x| ≤ 5/16 := by
  rw [abs_lt] at ha
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem terminal (a x : ℝ) (ha : -1/8 ≤ a)
    (h : |a-512*(x+1/2304)| ≤ 1/32) : -1/1152 < x := by
  linarith [(abs_le.mp h).2]

#print axioms localSplit
#print axioms crt
#print axioms rounded
#print axioms unique
#print axioms lift
#print axioms start
#print axioms transfer
#print axioms noWrap
#print axioms inside
#print axioms terminal
end BOC.HeightResidue
