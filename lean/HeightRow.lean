import Mathlib

namespace BOC.HeightRow

variable {p : ℕ} [hp : Fact p.Prime]

theorem unitSum {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (h : ∀ i ∈ s, ¬p ∣ d i) :
    padicNorm p (∑ i ∈ s, (1:ℚ) / d i) ≤ 1 := by
  refine padicNorm.sum_le' (fun i hi => ?_) zero_le_one
  rw [padicNorm.div, (padicNorm.nat_eq_one_iff (p := p) (d i)).mpr (h i hi)]
  simp

theorem pole {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (j : ι) (hj : j ∈ s) (hd : d j = p)
    (hu : ∀ i ∈ s, i ≠ j → ¬p ∣ d i) :
    padicNorm p (∑ i ∈ s, (1:ℚ) / d i) = p := by
  have h := unitSum (p := p) (s.erase j) d (fun i hi =>
    hu i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1)
  have u : padicNorm p ((1:ℚ) / d j) = p := by
    rw [hd, padicNorm.div, padicNorm.padicNorm_p_of_prime]
    simp
  have h1 : (1:ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [← Finset.add_sum_erase s (fun i => (1:ℚ) / d i) hj,
    padicNorm.add_eq_max_of_ne (by linarith), u, max_eq_left (by linarith)]

theorem oddFactor {x t q : ℕ} (h : x=t*q) (ho : Odd x)
    (k : x<3*q) : x=q := by
  have hq : 0 < q := by omega
  have ht : t<3 := by
    by_contra! hf
    have hm := Nat.mul_le_mul_right q hf
    omega
  obtain ⟨r,hr⟩ := ho
  interval_cases t <;> omega

omit hp in
theorem absorb (a b : ℚ) (h : padicNorm p a ≤ padicNorm p b) :
    max (max 1 (padicNorm p b)) (padicNorm p a) =
      max 1 (padicNorm p b) :=
  max_eq_left (h.trans (le_max_right _ _))

theorem wedge (a b c : ℚ) :
    (1*c-a*1,b*c-a*b) = (c-a,b*(c-a)) := by
  ext <;> ring

theorem divided (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    1/x-1/y=(y-x)/(x*y) := by
  field_simp

theorem paired (x t : ℝ) (h : |t| < x) :
    1/(x+t)+1/(x-t)-2/x=2*t^2/(x*(x+t)*(x-t)) := by
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  have hx : x ≠ 0 := by linarith
  have hp' : x+t ≠ 0 := by linarith
  have hm : x-t ≠ 0 := by linarith
  field_simp
  ring

#print axioms unitSum
#print axioms pole
#print axioms oddFactor
#print axioms absorb
#print axioms wedge
#print axioms divided
#print axioms paired
end BOC.HeightRow
