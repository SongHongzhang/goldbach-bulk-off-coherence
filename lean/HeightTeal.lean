import Mathlib
namespace BOC.HeightTeal

theorem twoPlane {R : Type*} [CommRing R] (a b s t x y : R) :
    let X := s*x - b*t*y
    let Y := a*t*x+(s+t)*y
    a*X^2+X*Y+b*Y^2 = (s^2+s*t+a*b*t^2)*(a*x^2+x*y+b*y^2) := by
  dsimp
  ring

theorem oddPlane {R : Type*} [CommRing R] (a b s t x y : R) :
    let X := s*x - b*t*y
    let Y := a*t*x + s*y
    a*X^2 + b*Y^2 = (s^2+a*b*t^2)*(a*x^2+b*y^2) := by
  dsimp
  ring

theorem liftTwo {R : Type*} [CommRing R] (a b u : R)
    (h : u+2*a*b*u^2 = -1) :
    1 + 2*u + a*b*(2*u)^2 = -1 := by
  linear_combination 2*h

theorem factor {R : Type*} [CommRing R] (x : R) :
    x^3+x-x^4-1 = -(x-1)*(x^3-1) := by ring

theorem gap (c : ℝ) : 2*c-2*(2*c^2-1) = 2*(1-c)*(1+2*c) := by ring

theorem counts (p : ℕ) (hp : 13 ≤ p) :
    p < 2*(2*((p-1)/3)) ∧ 2*(p-2*((p-1)/3)) < p := by omega

theorem overlap {G : Type*} [AddGroup G] [Fintype G] (s : Finset G)
    (g : G) (h : Fintype.card G < 2*s.card) :
    ∃ x ∈ s, x + g ∈ s := by
  classical
  let t := s.image (fun x => x+g)
  have ht : t.card = s.card := Finset.card_image_of_injective _
    (fun _ _ he => add_right_cancel he)
  by_contra! hc
  have hd : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hc x hx
  have he := Finset.card_le_univ (t ∪ s)
  rw [Finset.card_union_of_disjoint hd, ht] at he
  omega

theorem twoCoordinates (a b : ℝ) (h : ∀ x y : ℝ, 0 ≤ a*(x^2+y^2)+2*b*x*y) :
    |b| ≤ a := by
  rw [abs_le]
  constructor <;> linarith [h 1 1, h 1 (-1)]

#print axioms twoPlane
#print axioms oddPlane
#print axioms liftTwo
#print axioms factor
#print axioms gap
#print axioms counts
#print axioms overlap
#print axioms twoCoordinates
end BOC.HeightTeal
