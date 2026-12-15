import Mathlib

namespace BOC.ParityCost

variable (b : Fin 5 → ℝ) (a : Fin 5 → Fin 5 → ℝ)

def singles := b 0 + b 1 + b 2 + b 3 + b 4

def pairs := a 0 1 + a 0 2 + a 0 3 + a 0 4 + a 1 2 + a 1 3 + a 1 4 +
  a 2 3 + a 2 4 + a 3 4

def triples (g : Fin 5 → Fin 5 → Fin 5 → ℝ) :=
  g 0 1 2 + g 0 1 3 + g 0 1 4 + g 0 2 3 + g 0 2 4 +
  g 0 3 4 + g 1 2 3 + g 1 2 4 + g 1 3 4 + g 2 3 4

def five (t : ℝ) := singles b + pairs a - 4*t

theorem oddIdentity (t : ℝ) (q : Fin 5 → Fin 5 → Fin 5 → ℝ) :
    18*t = 3*five b a t + 3*singles b + triples q -
      triples (fun i j k => b i + b j + b k + q i j k - 3*t +
        a i j + a i k + a j k) := by
  unfold five triples singles pairs
  ring

theorem evenIdentity (t : ℝ) :
    6*t = five b a t + 3*singles b -
      pairs (fun i j => b i + b j - t + a i j) := by
  unfold five singles pairs
  ring

def matchings (g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) :=
  g 0 1 2 3 4 + g 0 1 3 2 4 + g 0 1 4 2 3 +
  g 1 0 2 3 4 + g 1 0 3 2 4 + g 1 0 4 2 3 +
  g 2 0 1 3 4 + g 2 0 3 1 4 + g 2 0 4 1 3 +
  g 3 0 1 2 4 + g 3 0 2 1 4 + g 3 0 4 1 2 +
  g 4 0 1 2 3 + g 4 0 2 1 3 + g 4 0 3 1 2

theorem matchIdentity (t : ℝ) (q : Fin 5 → Fin 5 → ℝ) :
    matchings (fun i j k l m => b i + q j k + q l m - 2*t) =
      3*singles b + 3*pairs q - 30*t := by
  unfold matchings singles pairs
  ring

theorem eliminate (t y s q f e m : ℝ)
    (ho : 18*t = 3*y + 3*s + q - f) (he : 6*t = y + 3*s - e)
    (hm : m = 3*s + 3*q - 30*t) :
    12*t = 7*y + 2*e + m - 3*f := by linarith

theorem cost (t y e m f : ℝ) (h : 12*t = 7*y + 2*e + m - 3*f) :
    12*t ≤ 7*max y 0 + 2*max e 0 + max m 0 + 3*max (-f) 0 := by
  linarith [le_max_left y (0:ℝ), le_max_left e (0:ℝ),
    le_max_left m (0:ℝ), le_max_left (-f) (0:ℝ)]

theorem lowerCost (y e m f : ℝ) (h : 12 = 7*y + 2*e + m - 3*f)
    (hy : y ≤ 0) (he : e ≤ 0) (hm : m ≤ 0) : f ≤ -4 := by linarith

theorem upperCost (y e m f : ℝ) (h : 12 = 7*y + 2*e + m - 3*f)
    (hf : 0 ≤ f) : 12 ≤ 7*y + 2*e + m := by linarith

theorem budgets :
    (2 * 0.21 : ℝ) < 0.49 ∧ (0.44 : ℝ) < 0.49 ∧
    (3 * 0.19 : ℝ) > 0.52 ∧ (0.36 + 0.19 : ℝ) > 0.52 := by norm_num

end BOC.ParityCost
#print axioms BOC.ParityCost.oddIdentity
#print axioms BOC.ParityCost.evenIdentity
#print axioms BOC.ParityCost.matchIdentity
#print axioms BOC.ParityCost.eliminate
#print axioms BOC.ParityCost.cost
#print axioms BOC.ParityCost.lowerCost
#print axioms BOC.ParityCost.upperCost
#print axioms BOC.ParityCost.budgets
