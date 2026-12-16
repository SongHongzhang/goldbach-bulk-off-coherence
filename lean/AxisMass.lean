import Mathlib

namespace BOC.AxisMass

theorem signed (r s c : ℝ) :
    (r - s + c^2*s) - 2*c*(c*s) + c^2*s = r - s := by ring

theorem unsigned (r s c : ℝ) :
    (r - s + c^2*s) + 2*c*(c*s) + c^2*s = r - s + 4*c^2*s := by ring

theorem separate (r s c : ℝ) :
    (r - s + c^2*s) - c*(c*s) = r - s ∧
    (r - s + c^2*s) + c*(c*s) = r - s + 2*c^2*s := by
  constructor <;> ring

theorem envelope {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x-y| ≤ x+y := by
  rw [abs_le]
  constructor <;> linarith

theorem rounding (k t : ℝ) :
    (1-t)*k + t*(k+1) = k+t ∧
    (1-t)*k^2 + t*(k+1)^2 - (k+t)^2 = t*(1-t) := by
  constructor <;> ring

theorem perturbed {x y u v B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |(x+u)*(y+v)-x*y| ≤ 2*B+1 := by
  rw [show (x+u)*(y+v)-x*y = x*v+u*y+u*v by ring]
  calc
    _ ≤ |x*v+u*y| + |u*v| := abs_add_le _ _
    _ ≤ |x*v| + |u*y| + |u*v| := by gcongr; exact abs_add_le _ _
    _ ≤ B*1 + 1*B + 1*1 := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx))
        (mul_le_mul hu hy (abs_nonneg _) zero_le_one)) (mul_le_mul hu hv (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem pad {a k r : ℝ} (ha : |a| ≤ r) :
    let d := 2*(r+|k|)+4
    let p := 3*d/4 + (a-k)/2
    let m := d/4 - (a-k)/2
    1 ≤ m ∧ m + 2 ≤ p ∧ p+m=d ∧ p-3*m=2*(a-k) ∧
    0 ≤ p-(r+a)/2 ∧ 0 ≤ m-(r-a)/2 := by
  dsimp
  have h := abs_le.mp ha
  have hk := abs_le.mp (le_refl |k|)
  have hr := (abs_nonneg a).trans ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg k]

theorem minimal {r k d : ℝ} (hm : (r-k)/2 ≤ d/4) (hp : 0 ≤ d/2-r-k) :
    2*(r+|k|) ≤ d := by
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

end BOC.AxisMass

#print axioms BOC.AxisMass.signed
#print axioms BOC.AxisMass.unsigned
#print axioms BOC.AxisMass.separate
#print axioms BOC.AxisMass.envelope
#print axioms BOC.AxisMass.rounding
#print axioms BOC.AxisMass.perturbed
#print axioms BOC.AxisMass.pad
#print axioms BOC.AxisMass.minimal
