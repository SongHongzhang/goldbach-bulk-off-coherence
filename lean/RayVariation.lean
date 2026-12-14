import Mathlib

namespace BOC.RayVariation

open Complex

theorem multiplier (x z : ℂ) (h : x + z ≠ 0) :
    z + ((x+z)*(z/(x+z))^2 - 2*z*(z/(x+z))) =
      z*x/(x+z) := by
  field_simp
  ring

theorem difference (x z w : ℂ) (hz : x + z ≠ 0) (hw : x + w ≠ 0) :
    z*x/(x+z) - w*x/(x+w) = x^2*(z-w)/((x+z)*(x+w)) := by
  field_simp
  ring

theorem vary (x z w : ℂ) (hz : x + z ≠ 0) (hw : x + w ≠ 0) :
    z/(x+z) - w/(x+w) = x*(z-w)/((x+z)*(x+w)) := by
  field_simp
  ring

theorem split (x y z : ℂ) (hx : x + z ≠ 0) (hy : y + z ≠ 0) :
    z*x/(x+z) - z*y/(y+z) = (x-y)*(z/(x+z))*(z/(y+z)) := by
  field_simp
  ring

theorem endpoint (a b c f z : ℂ) :
    (a + b - z*c) - z*(f-c) - b = a - z*f := by ring

theorem residual {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    B x x - B y y = B (x-y) x + B y (x-y) := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

theorem realRay (a b t : ℝ) (h : a^2 + b^2 = 1) :
    (t+a)^2+b^2 = t^2+2*a*t+1 := by
  nlinarith

end BOC.RayVariation
#print axioms BOC.RayVariation.multiplier
#print axioms BOC.RayVariation.difference
#print axioms BOC.RayVariation.vary
#print axioms BOC.RayVariation.split
#print axioms BOC.RayVariation.endpoint
#print axioms BOC.RayVariation.residual
#print axioms BOC.RayVariation.realRay
