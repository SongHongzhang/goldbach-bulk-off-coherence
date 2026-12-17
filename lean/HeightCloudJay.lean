import Mathlib

namespace BOC.HeightCloudJay

open Finset

theorem orbit (G : Type) [CommGroup G] (a b c : G)
    (ha : a ∈ Subgroup.zpowers c) (hb : b ∈ Subgroup.zpowers c) :
    a/b ∈ Subgroup.zpowers c :=
  (Subgroup.zpowers c).div_mem ha hb

theorem twoSigns {R : Type} [CommRing R] (u v : Rˣ) (g : Rˣ)
    (p : u ∈ Subgroup.zpowers g) (q : v ∈ Subgroup.zpowers g)
    (h : (u:R) = -(v:R)) : (-1 : Rˣ) ∈ Subgroup.zpowers g := by
  have e : u = -v := by exact Units.ext h
  have k := (Subgroup.zpowers g).div_mem p q
  rw [e, neg_div, div_self' v] at k
  exact k

theorem maxOrbit (G : Type) [CommGroup G] (x t g : G)
    (h : x ∈ Subgroup.zpowers g) :
    t*x ∈ Subgroup.zpowers g ↔ t ∈ Subgroup.zpowers g := by
  constructor
  · intro ht
    simpa using (Subgroup.zpowers g).div_mem ht h
  · exact fun ht => (Subgroup.zpowers g).mul_mem ht h

theorem factor (p : ℝ) (hp : 2 < p) :
    (1-1/p)*(1-1/(p-1)^2) = 1-1/(p-1) ∧
    (1-1/(p-1))*(1+1/(p-2)) = 1 := by
  have a : p ≠ 0 := by linarith
  have b : p-1 ≠ 0 := by linarith
  have c : p-2 ≠ 0 := by linarith
  constructor <;> field_simp <;> ring

theorem sieveStep (a b c d r s : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : a-b ≤ r) (k : c-d ≤ s) :
    a*c-b*d ≤ r*d+a*s := by
  nlinarith [mul_le_mul_of_nonneg_right h hd, mul_le_mul_of_nonneg_left k ha]

theorem select (p k : ℤ) : k*p-(k-1)*p=p := by ring

theorem compareCosts (a b c d x : ℝ)
    (h : x ≤ a) (k : a ≤ x+b) (u : 0 ≤ d) (t : d ≤ c) :
    x-c ≤ a-d ∧ a-d ≤ x+b := by constructor <;> linarith

#print axioms orbit
#print axioms twoSigns
#print axioms maxOrbit
#print axioms factor
#print axioms sieveStep
#print axioms select
#print axioms compareCosts

end BOC.HeightCloudJay
