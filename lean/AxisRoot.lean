import Mathlib

namespace BOC.AxisRoot
open Finset

variable {V : Type*} [DecidableEq V]
def e (i : V) : V → ℤ := fun j => if j = i then 1 else 0

theorem path (r : V → V → Prop) (L : Submodule ℤ (V → ℤ))
    (edge : ∀ x y, r x y → e x - e y ∈ L) {x y : V}
    (h : Relation.ReflTransGen r x y) : e x - e y ∈ L := by
  induction h with
  | refl => simp
  | @tail a b _ hab ih =>
    simpa using L.add_mem ih (edge a b hab)

theorem contract (s : Finset V) (f : V → ℤ) (o : V) :
    ∑ i ∈ s, f i • (e i - e o) =
    (∑ i ∈ s, f i • e i) - (∑ i ∈ s, f i) • e o := by
  simp only [smul_sub, sum_sub_distrib, sum_smul]

theorem eliminate (s : Finset V) (f : V → ℤ) (o : V)
    (L : Submodule ℤ (V → ℤ)) (h : ∀ i ∈ s, e i - e o ∈ L)
    (hz : ∑ i ∈ s, f i = 0) : ∑ i ∈ s, f i • e i ∈ L := by
  have t : ∑ i ∈ s, f i • (e i - e o) ∈ L :=
    L.sum_mem fun i hi => L.smul_mem _ (h i hi)
  rw [contract, hz, zero_smul, sub_zero] at t
  exact t

theorem pin (x y : V) (L : Submodule ℤ (V → ℤ))
    (h : e x - e y ∈ L) (hx : e x ∈ L) : e y ∈ L := by
  simpa using L.sub_mem hx h

theorem mass (s : Finset V) (x : V) (h : x ∈ s) :
    ∑ j ∈ s, e x j = 1 := by simp [e, h]

theorem gain (q m v : ℝ) : m + (v-m)*q - (v-1)*q = q+(1-q)*m := by ring

theorem recover (q g t m : ℝ) (h : g = q*t+(1-q)*m) (hq : q < 1) :
    (g-q*t)/(1-q)=m := by
  apply (div_eq_iff (by linarith : 1-q ≠ 0)).mpr
  rw [h]
  ring

theorem forced (s t : Finset V) (w : V → ℝ) (h : t ⊆ s)
    (kill : ∀ x ∈ t, w x = 0) (cap : ∀ x ∈ s, w x ≤ 2) :
    ∑ x ∈ s, w x ≤ 2*((s.card:ℝ)-t.card) := by
  have z : ∑ x ∈ t, w x = 0 := sum_eq_zero kill
  have b := sum_le_sum (s := s \ t) (f := w) (g := fun _ => (2:ℝ))
    (fun i hi => cap i (mem_sdiff.mp hi).1)
  have a := sum_sdiff h (f := w)
  rw [z, add_zero] at a
  rw [a, sum_const, nsmul_eq_mul, card_sdiff_of_subset h,
      Nat.cast_sub (card_le_card h), mul_comm] at b
  exact b

end BOC.AxisRoot
#print axioms BOC.AxisRoot.path
#print axioms BOC.AxisRoot.contract
#print axioms BOC.AxisRoot.eliminate
#print axioms BOC.AxisRoot.pin
#print axioms BOC.AxisRoot.mass
#print axioms BOC.AxisRoot.gain
#print axioms BOC.AxisRoot.recover
#print axioms BOC.AxisRoot.forced
