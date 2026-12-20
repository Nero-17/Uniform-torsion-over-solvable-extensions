import SearchTableRep

namespace Q473Plus.Effect.FiniteProof
open IntermediateField NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 3000000

variable (K : Type) [Field K] [CharZero K] {L : Type} [Field L] [NumberField L]
  [Algebra K L] (α : L) (hα : ℚ⟮α⟯ = ⊤)

include hα in
theorem relativeGenerator_of_absolute : K⟮α⟯ = ⊤ := by
  have h : ℚ⟮α⟯ ≤ (K⟮α⟯).restrictScalars ℚ := by
    rw [adjoin_simple_le_iff]
    exact mem_adjoin_simple_self K α
  rw [hα] at h
  exact top_unique (fun x _ => h (show x ∈ (⊤ : IntermediateField ℚ L) from trivial))

variable [FiniteDimensional K L]

noncomputable def relativePowerBasis (h : ℚ⟮α⟯ = ⊤) : PowerBasis K L :=
  (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K α)).map
    ((IntermediateField.equivOfEq (relativeGenerator_of_absolute K α h)).trans
      IntermediateField.topEquiv)

theorem relativePowerBasis_apply (h : ℚ⟮α⟯ = ⊤)
    (i : Fin (relativePowerBasis K α h).dim) :
    (relativePowerBasis K α h).basis i = α ^ (i : ℕ) := by
  rw [PowerBasis.basis_eq_pow]
  rfl

variable {K} [Encodable K] [DecidableEq K] {Ω : Type} [Field Ω] [Algebra K Ω]
  [IsAlgClosed Ω] (machine : UniformLogMachine) [DecidableEq L]
  (ι : L →ₐ[K] Ω) (f : Coeff) (rep : Payload.Represents f α)
  {z : ℕ} (basis : Module.Basis (Fin z) ℤ (𝓞 L))
  (v : Fin z → L) (hv : ∀ i, v i = (basis i : L))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

noncomputable def tableNumberAtlasPower (h : ℚ⟮α⟯ = ⊤) :
    {D : AtlasField K Ω machine.solver //
      D.field = f ∧ fieldShape D.field = true ∧
      (∃ e : D.L = L, cast e D.α = α ∧ ∀ x : D.L, D.omegaL.algebraMap x = ι (cast e x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} :=
  tableNumberAtlasRep machine L ι α f rep (relativePowerBasis K α h).basis
    (fun i => α ^ (i : ℕ)) (fun i => (relativePowerBasis_apply K α h i).symm)
    basis v hv empty

#print axioms relativeGenerator_of_absolute
#print axioms relativePowerBasis_apply
#print axioms tableNumberAtlasPower
end Q473Plus.Effect.FiniteProof
