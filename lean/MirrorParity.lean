import Mathlib

namespace BOC.MirrorParity

open Finset

theorem reflect {ι : Type*} (s : Finset ι) (m a b : ι → ℤ)
    (f : ι → ι) (e : ℤ)
    (hs : ∀ i ∈ s, f i ∈ s) (hf : ∀ i ∈ s, f (f i) = i)
    (hz : ∑ i ∈ s, m i = 0)
    (h : ∀ i ∈ s, m i - b i = e * a (f i)) :
    ∑ i ∈ s, b i = -e * ∑ i ∈ s, a i := by
  have q : ∑ i ∈ s, a i = ∑ i ∈ s, a (f i) :=
    sum_bij' (fun i _ => f i) (fun i _ => f i) hs hs hf hf
      (fun i hi => by rw [hf i hi])
  have t : ∑ i ∈ s, (m i - b i) = ∑ i ∈ s, e * a (f i) := sum_congr rfl h
  rw [sum_sub_distrib, hz, ← mul_sum, ← q] at t
  rw [neg_mul]
  omega

theorem window (x d T n : ℝ) (ht : 0 < T) (hd : 0 < d)
    (hu : x ≤ 2*n) (h : T < x/d) :
    d ≤ 2*n/T := by
  rw [le_div_iff₀ ht]
  have := (lt_div_iff₀ hd).mp h
  nlinarith

theorem edge (x d T n H : ℝ) (ht : 0 < T) (hd : 0 < d)
    (hx : n / H ≤ x) (h : x/d ≤ T) :
    n/H/T ≤ d := by
  rw [div_le_iff₀ ht]
  have := (div_le_iff₀ hd).mp h
  nlinarith

theorem odd (a b : ℤ) (h : b = a) :
    (a+b)/2 = a ∧ (3*a-b)/2 = a := by omega

theorem even (a b : ℤ) (h : b = -a) :
    (a+b)/2 = 0 ∧ (3*a-b)/2 = 2*a := by omega

theorem splitPair (p q a b c d : ℝ) :
    (p-a)*(q-b)-(p-(a+c)/2)*(q-(3*b-d)/2) =
    (c-a)/2*(q-b) - (p-a)*(d-b)/2 + (c-a)*(d-b)/4 := by ring

theorem orient {ι : Type*} (s : Finset ι) (o c : ι → ℝ)
    (f : ι → ι) (hs : ∀ i ∈ s, f i ∈ s) (hf : ∀ i ∈ s, f (f i) = i) :
    ∑ i ∈ s, ((o i+c i)*(o (f i)+c (f i))) =
      (∑ i ∈ s, o i*(o (f i)+2*c (f i))) + ∑ i ∈ s, c i*c (f i) := by
  have q : ∑ i ∈ s, c i*o (f i) = ∑ i ∈ s, o i*c (f i) :=
    sum_bij' (fun i _ => f i) (fun i _ => f i) hs hs hf hf
      (fun i hi => by rw [hf i hi, mul_comm])
  simp_rw [add_mul, mul_add, sum_add_distrib, q, mul_left_comm (o _) (2:ℝ), ← mul_sum]
  ring

theorem correction (a b c d : ℝ) :
    ((c-a)/2)*((d-b)/2) = (c*d-c*b-a*d+a*b)/4 := by ring

end BOC.MirrorParity
#print axioms BOC.MirrorParity.reflect
#print axioms BOC.MirrorParity.window
#print axioms BOC.MirrorParity.edge
#print axioms BOC.MirrorParity.odd
#print axioms BOC.MirrorParity.even
#print axioms BOC.MirrorParity.splitPair
#print axioms BOC.MirrorParity.orient
#print axioms BOC.MirrorParity.correction
