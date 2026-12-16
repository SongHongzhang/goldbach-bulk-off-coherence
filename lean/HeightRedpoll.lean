import Mathlib
namespace BOC.HeightRedpoll
open Finset

def chi (x : ZMod 17) : ℤ :=
  if x = 0 then 0 else if x ∈ ({1,2,4,8,9,13,15,16} : Finset (ZMod 17)) then 1 else -1

def count (w : ZMod 17) (s : ℤ) : ℕ :=
  ((univ : Finset (ZMod 17)).filter fun a => chi a * chi (w-a) = s).card

set_option maxHeartbeats 3200000 in
theorem rows : ∀ w : ZMod 17, count w 1 = (if w=0 then 16 else 7) ∧
    count w (-1) = (if w=0 then 0 else 8) := by decide

set_option maxHeartbeats 1000000 in
theorem invariantScale : ∀ a b : ZMod 17, chi (a*b) = chi a * chi b := by decide

theorem model (a t : ℝ) :
    a*(15+t)/15-a*(17*t-1)/15/17 = a*256/255 := by ring

theorem sameRow (x y z : ℝ) (h : y=z) :
    (x-y/17) + z/17 = x := by rw [h]; ring

theorem zeroSum (x y : ℤ) (h : x=y) (hx : x*x=1) : x*y=1 := by rw [← h]; exact hx

theorem split {ι : Type*} (s : Finset ι) (a x y : ι → ℝ) :
    (∑ i ∈ s, a i * x i) =
    (∑ i ∈ s, a i * (x i-y i/17)) + (∑ i ∈ s, a i*y i)/17 := by
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem budget (x y a b e : ℝ) (h : x+y ≤ a+b+e) : x-a ≤ e-(y-b) := by linarith

theorem phase (u v : ℝ) : (u+v)/16/15 = u/240+v/240 := by ring

#print axioms rows
#print axioms invariantScale
#print axioms model
#print axioms sameRow
#print axioms zeroSum
#print axioms split
#print axioms budget
#print axioms phase
end BOC.HeightRedpoll
