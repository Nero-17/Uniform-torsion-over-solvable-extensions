import Q473.Polar.Gap
import Q473.Polar.Saturation

namespace Q473.PolarBridge

open Q473.Polar

variable {R A : Type*} [Ring R] [NormedRing A] [Algebra ℚ A]

def shortLattice (f : R →+* A) (r : ℝ) : Submodule ℤ R :=
  ((shortSpan f.toAddMonoidHom.range r).restrictScalars ℤ).comap
    f.toAddMonoidHom.toIntLinearMap

variable (f : R →+* A) (r : ℝ)

theorem mem_shortLattice (x : R) :
    x ∈ shortLattice f r ↔ f x ∈ shortSpan f.toAddMonoidHom.range r := Iff.rfl

theorem shortLattice_saturated :
    ∀ a : ℤ, a ≠ 0 → ∀ x : R, a • x ∈ shortLattice f r → x ∈ shortLattice f r := by
  intro a ha x hx
  rw [mem_shortLattice, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at hx
  rw [mem_shortLattice]
  exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0)).mp hx

theorem one_mem_shortLattice (hone : (1 : A) ∈ shortSpan f.toAddMonoidHom.range r) :
    (1 : R) ∈ shortLattice f r := by
  rw [mem_shortLattice, map_one]
  exact hone

/-- The rational span of the entire short lattice agrees with the span of
the short vectors. Passing to the integral saturation preserves its rank. -/
theorem shortLattice_finrank [Module.Finite ℤ R] (hf : Function.Injective f) :
    Module.finrank ℤ (shortLattice f r) =
      Module.finrank ℚ (shortSpan f.toAddMonoidHom.range r) := by
  let g : shortLattice f r →ₗ[ℤ] A :=
    f.toAddMonoidHom.toIntLinearMap.comp (shortLattice f r).subtype
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hf h)
  have hspan : Submodule.span ℚ (g.range : Set A) = shortSpan f.toAddMonoidHom.range r := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact (mem_shortLattice f r x).mp x.property
    · apply Submodule.span_mono
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      exact ⟨⟨x, (mem_shortLattice f r x).mpr (Submodule.subset_span ⟨⟨x, rfl⟩, hx⟩)⟩, rfl⟩
  have ht : Module.IsTorsionFree ℤ A := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a x hx
    rw [← Int.cast_smul_eq_zsmul ℚ] at hx
    exact (smul_eq_zero.mp hx).imp_left Int.cast_eq_zero.mp
  rw [← hspan, Submodule.finrank_span_eq_finrank ℚ g.range,
    LinearMap.finrank_range_of_inj hg]

variable (hspan : Submodule.span ℚ (Set.range f) = ⊤)
  (hproper : shortSpan f.toAddMonoidHom.range r ≠ ⊤)

include hspan hproper in
theorem shortLattice_ne_top : shortLattice f r ≠ ⊤ := by
  intro h
  apply hproper
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact (mem_shortLattice f r x).mp (by rw [h]; trivial)

include hspan hproper in
theorem shortLattice_split [Module.Finite ℤ R] :
    ∃ (π : R →+ shortLattice f r) (φ : R →+ ℤ) (z : R),
      (∀ x : shortLattice f r, π (x : R) = x) ∧
      (∀ x : shortLattice f r, φ (x : R) = 0) ∧ φ z = 1 ∧ π z = 0 :=
  splitting_of_saturated _ (shortLattice_ne_top f r hspan hproper)
    (shortLattice_saturated f r)

def pairIncl (O : Submodule ℤ R) : (O × O) →+ R × R where
  toFun x := (x.1, x.2)
  map_zero' := rfl
  map_add' _ _ := rfl

def pairShear (O : Submodule ℤ R) (z w : R) : (O × O) →+ R × R where
  toFun x := (z * (x.2 : R), -w * (x.1 : R))
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]

include hspan hproper in
theorem primitive_pair [Module.Finite ℤ R]
    (hone : (1 : A) ∈ shortSpan f.toAddMonoidHom.range r) :
    ∃ (z : R) (π : R × R →+ shortLattice f r × shortLattice f r)
      (φ : R × R →+ ℤ) (x₀ : shortLattice f r × shortLattice f r),
      (∀ y, π (pairIncl (shortLattice f r) y) = y) ∧
      (∀ y, φ (pairIncl (shortLattice f r) y) = 0) ∧
      ∀ w, φ (pairShear (shortLattice f r) z w x₀) = -1 := by
  obtain ⟨π, φ, z, hπ, hφ, hz, _⟩ := shortLattice_split f r hspan hproper
  let u : shortLattice f r := ⟨1, one_mem_shortLattice f r hone⟩
  refine ⟨z, π.prodMap π, φ.comp (AddMonoidHom.fst R R), (0, -u), ?_, ?_, ?_⟩
  · intro y
    exact Prod.ext (hπ y.1) (hπ y.2)
  · intro y
    exact hφ y.1
  · intro w
    change φ (z * (-1)) = -1
    rw [mul_neg_one, map_neg, hz]

end Q473.PolarBridge
