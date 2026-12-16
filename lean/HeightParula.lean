import Mathlib

namespace BOC.HeightParula
open Finset

def orders : List (ℕ × ℕ) :=
  [(5,4),(7,6),(11,5),(13,12),(17,8),(19,9),(31,10),(37,36),(41,20),
   (61,60),(73,18),(97,48),(109,36),(151,30),(241,24),(257,16),(331,15)]

def exactOrder (a : ℕ × ℕ) : Bool :=
  ((a.1-2)^a.2 % a.1 == 1) &&
  (List.range (a.2-1)).all (fun i => (a.1-2)^(i+1) % a.1 != 1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem orderTable : orders.all exactOrder = true := by decide +kernel

theorem capacity :
    (144/4+144/6+144/8+144/9+144/12+144/16+144/18+
      144/24+144/36+144/36+144/48 : ℕ) = 140 := by decide

theorem singletons (a b c : ℕ) (ha : 5 ≤ a+b) (hb : a+2*b+c ≤ 6) :
    4 ≤ a := by omega

def fits (j : ℕ) := [1,2,3,4,6,12].filter (fun d : ℕ => j % d == 0)

theorem fourSingletons : ∀ j : Fin 12, 4 ≤ (fits j.val).length →
    (j.val = 0 ∨ (j.val = 6 ∧ fits j.val = [1,2,3,6])) := by decide +kernel

theorem columnCap (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 4)
    (hc : 2*(5-b) ≤ a) : b = 4 := by omega

theorem strips (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 2)
    (hc : c ≤ 1) (h : 8 ≤ a+b+c+1) :
    a = 4 ∧ b = 2 ∧ c = 1 := by omega

theorem orbit (j : ℕ) (i : 9 ∣ j) (k : 16 ∣ j)
    (l : 5 ∣ j) : 720 ∣ j := by omega

theorem count :
    (2*6*(2*Nat.factorial 5)*(8*2*Nat.factorial 3*12) : ℕ) =
      2304*1440 ∧ 2304*1440 = 3317760 ∧ 3317760 < 200000000 := by decide

#print axioms orderTable
#print axioms capacity
#print axioms singletons
#print axioms fourSingletons
#print axioms columnCap
#print axioms strips
#print axioms orbit
#print axioms count

end BOC.HeightParula
