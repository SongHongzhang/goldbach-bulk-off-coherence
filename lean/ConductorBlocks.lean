import Mathlib

open Finset DirichletCharacter
noncomputable section
namespace BOC.ConductorBlocks

variable {L : ℕ} [NeZero L]

/-- A necessary divisibility condition for interaction at level L. -/
theorem common (χ ψ : DirichletCharacter ℂ L) (m : ℕ)
    (hl : Nat.lcm χ.conductor ψ.conductor = L)
    (hg : (χ*ψ).conductor ∣ L / Nat.gcd L m) :
    Nat.gcd χ.conductor m = Nat.gcd L m := by
  let b := L / Nat.gcd L m
  have eq : Nat.gcd L m * b = L := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (eq.symm ▸ NeZero.pos L)
  have hf : ψ.conductor ∣ χ.conductor * b := by
    have h := conductor_mul_dvd_lcm_conductor χ⁻¹ (χ*ψ)
    rw [inv_mul_cancel_left, conductor_inv] at h
    exact h.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_of_dvd_right hg _))
  have hd : Nat.gcd L m ∣ χ.conductor := by
    apply Nat.dvd_of_mul_dvd_mul_right hb
    rw [eq]
    have hl' := Nat.lcm_dvd (dvd_mul_right χ.conductor b) hf
    rwa [hl] at hl'
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans χ.conductor_dvd_level) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd hd (Nat.gcd_dvd_right _ _))

/-- A nonzero Gauss sum at the additive frequency -m forces both gcds to agree. -/
theorem block (χ ψ : DirichletCharacter ℂ L) (m : ℕ)
    (hl : Nat.lcm χ.conductor ψ.conductor = L)
    (hne : gaussSum (χ*ψ) (ZMod.stdAddChar.mulShift (-(m : ZMod L))) ≠ 0) :
    Nat.gcd χ.conductor m = Nat.gcd L m ∧ Nat.gcd ψ.conductor m = Nat.gcd L m := by
  let b := L / Nat.gcd L m
  have eq : Nat.gcd L m * b = L := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hd : b ∣ L := ⟨Nat.gcd L m, by rw [mul_comm, eq]⟩
  have hv : L ∣ m*b := by
    have h := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right L m) b
    rwa [eq] at h
  have hz : (m : ZMod L)*b = 0 := by rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact hv
  have hs : (ZMod.stdAddChar.mulShift (-(m : ZMod L))).mulShift b = 1 := by
    ext1 a
    simp [AddChar.mulShift_apply, ← mul_assoc, hz]
  have hg : (χ*ψ).conductor ∣ b := conductor_dvd_of_mem_conductorSet _
    (factorsThrough_of_gaussSum_ne_zero _ hd hs hne)
  exact ⟨common χ ψ m hl hg, common ψ χ m (by rw [Nat.lcm_comm]; exact hl)
    (by rw [mul_comm]; exact hg)⟩

/-- The two orientations allow the positive and negative power shifts. -/
theorem spacing {d u v a b i j M D : ℕ} (ho : Odd d) (hu : 0 < u) (hv : 0 < v)
    (hus : u ≤ M) (hvs : v ≤ M) (hd : M*M*2^D ≤ d)
    (ha : d ∣ u*a) (hb : d ∣ v*b) (hij : i < j)
    (he : b + 2^i = a + 2^j ∨ a + 2^i = b + 2^j) : i+D ≤ j := by
  have hp : 2^j = 2^i + 2^i*(2^(j-i)-1) := by
    have h : 0 < 2^(j-i) := by positivity
    change (2:ℕ)^j = _
    conv_rhs => lhs; rw [← Nat.mul_one (2^i)]
    rw [← Nat.left_distrib, Nat.add_sub_of_le h, ← pow_add, Nat.add_sub_of_le hij.le]
  have ht : 0 < 2^(j-i)-1 := by
    have : 1 < (2:ℕ)^(j-i) := one_lt_pow₀ (by decide) (by omega)
    omega
  have ha' : d ∣ u*v*a := by rw [mul_right_comm]; exact dvd_mul_of_dvd_left ha _
  have hb' : d ∣ u*v*b := by rw [mul_assoc]; exact dvd_mul_of_dvd_right hb _
  have hr : d ∣ u*v*(2^i*(2^(j-i)-1)) := by
    rcases he with e|e
    · rw [hp] at e
      have : b = a + 2^i*(2^(j-i)-1) := by omega
      rwa [this, mul_add, Nat.dvd_add_right ha'] at hb'
    · rw [hp] at e
      have : a = b + 2^i*(2^(j-i)-1) := by omega
      rwa [this, mul_add, Nat.dvd_add_right hb'] at ha'
  rw [mul_comm (2^i), ← mul_assoc] at hr
  have hl := Nat.le_of_dvd (by positivity)
    (((Nat.coprime_two_right.mpr ho).pow_right i).dvd_of_dvd_mul_right hr)
  by_contra! h
  have hpow : (2:ℕ)^(j-i) ≤ 2^D :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hu' : u*v*(2^(j-i)-1) < M*M*2^D :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : 2^(j-i)-1 < 2^D) (by positivity))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hus hvs))
  omega

theorem count {s : Finset ℕ} {D N : ℕ} (hl : ∀ i ∈ s, i ≤ N)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → i+D ≤ j) :
    s.card * D ≤ N+D := by
  have hv : (s ×ˢ range D).card ≤ (range (N+D)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
    · rintro ⟨i,k⟩ hk
      simp only [mem_coe, mem_product, mem_range] at hk ⊢
      have := hl i hk.1
      omega
    · rintro ⟨i,k⟩ hi ⟨j,l⟩ hj e
      simp only [mem_coe, mem_product, mem_range, Prod.mk.injEq] at hi hj e ⊢
      have := h i hi.1 j hj.1
      have := h j hj.1 i hi.1
      omega
  simpa using hv

end BOC.ConductorBlocks
#print axioms BOC.ConductorBlocks.common
#print axioms BOC.ConductorBlocks.block
#print axioms BOC.ConductorBlocks.spacing
#print axioms BOC.ConductorBlocks.count
