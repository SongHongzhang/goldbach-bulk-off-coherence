import Mathlib

noncomputable section
namespace BOC.HalfMask
open Finset

theorem cutoff {x y n L : ℕ} (h : n ≤ x+y+L)
    (hx : 2*x+2*L < n) (hy : 2*y+2*L < n) : False := by omega

theorem centre {x y n L : ℕ} (h : x+y=n)
    (hx : n ≤ 2*x+2*L) (hy : n ≤ 2*y+2*L) :
    n ≤ 2*x+2*L ∧ 2*x ≤ n+2*L := by omega

theorem expand {a b : ℝ} (h : a=0 ∨ b=0) :
    (1+a)*(1+b)-1 = a+b := by rcases h with h | h <;> simp [h]

theorem signed {ι : Type*} (S : Finset ι) (g a : ι → ℝ) (f : ι → ι)
    (h : ∀ i ∈ S, a i = 0 ∨ a (f i) = 0) :
    (∑ i ∈ S, g i * ((1+a i)*(1+a (f i))-1)) =
    (∑ i ∈ S, g i * a i) + ∑ i ∈ S, g i * a (f i) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [expand (h i hi),mul_add]

theorem incidence {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → κ → ℝ) :
    (∑ x ∈ s, (∑ q ∈ t, a x q)^2) =
      ∑ q ∈ t, ∑ r ∈ t, ∑ x ∈ s, a x q * a x r := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_comm

theorem congruences {c x n r l v : ℕ} (h : r ∣ n-c*x)
    (hn : c*x ≤ n) (hv : x ≤ v) (hl : l ∣ v-x)
    (hr : Nat.Coprime n r) (he : Nat.Coprime v l) :
    Nat.Coprime x (Nat.lcm r l) := by
  have aux {a b d : ℕ} (had : Nat.Coprime a d)
      (hh : d ∣ a-b) (hba : b ≤ a) : Nat.Coprime b d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← had.gcd_eq_one]
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right b d)
    rw [← Nat.sub_add_cancel hba]
    exact dvd_add ((Nat.gcd_dvd_right b d).trans hh) (Nat.gcd_dvd_left b d)
  exact ((aux hr h hn).of_dvd_left (dvd_mul_left x c) |>.mul_right (aux he hl hv)).of_dvd_right
    (Nat.lcm_dvd (dvd_mul_right r l) (dvd_mul_left l r))

theorem three {K : Type*} [Field K] [DecidableEq K] {v n : K}
    (hv : v ≠ 0) (hn : n ≠ 0) (hd : v ≠ n) :
    ({0,v,n} : Finset K).card = 3 := by
  simp [Ne.symm hv, Ne.symm hn, hd]

theorem budget {z a b Y : ℝ} (h : z = a - b) (hb : 0 ≤ b) (ha : a ≤ Y) :
    z ≤ Y := by linarith

end BOC.HalfMask
#print axioms BOC.HalfMask.cutoff
#print axioms BOC.HalfMask.centre
#print axioms BOC.HalfMask.expand
#print axioms BOC.HalfMask.signed
#print axioms BOC.HalfMask.incidence
#print axioms BOC.HalfMask.congruences
#print axioms BOC.HalfMask.three
#print axioms BOC.HalfMask.budget
