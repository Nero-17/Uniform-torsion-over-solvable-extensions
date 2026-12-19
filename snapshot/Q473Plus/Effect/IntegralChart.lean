import Q473Plus.Effect.CoordinateAlgebra
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry HomogeneousLocalization MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type} [Fintype I]

theorem degree_zero_int (a : grading I 0) : ∃ z : ℤ, (z : grading I 0) = a := by
  have h := a.property
  change a.val ∈ homogeneousSubmodule I ℤ 0 at h
  rw [homogeneousSubmodule_zero,Submodule.mem_one] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  apply Subtype.ext
  change ((algebraMap (grading I 0) (MvPolynomial I ℤ)) (z : grading I 0)) = a.val
  rw [map_intCast]
  simpa using hz

theorem chart_generated {R : Type} [CommRing R] (j : I)
    (φ : Γ(projective I,coordOpen j) →+* R) (B : Subring R)
    (h : ∀ i, φ (coordRatio i j) ∈ B) :
    ∀ v, φ v ∈ B := by
  let f := Proj.basicOpenIsoAway (grading I) (X j) (isHomogeneous_X ℤ j) (by decide)
  intro v
  obtain ⟨y,rfl⟩ := f.commRingCatIsoToRingEquiv.surjective v
  have hy : y ∈ Algebra.adjoin (grading I 0) (Set.range (fun i => awayRatio i j)) := by
    rw [coordinate_adjoin]; trivial
  let ψ := φ.comp f.hom.hom
  change ψ y ∈ B
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | algebraMap a =>
    obtain ⟨z,rfl⟩ := degree_zero_int a
    rw [map_intCast,map_intCast]
    exact intCast_mem B z
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
end
end Q473Plus.Effect.Payload
