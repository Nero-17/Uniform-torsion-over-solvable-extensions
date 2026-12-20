import SearchBasisCandidates
import SearchTableRep

namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 3000000

/-- The two pointwise equalities specify a successful check against given bases.
Deciding whether an arbitrary decoded pair gives bases remains a separate task. -/
theorem basisAtlas_hit {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (machine : UniformLogMachine)
    (L : Type) [Field L] [DecidableEq L] [Algebra K L] [FiniteDimensional K L] [NumberField L]
    (ι : L →ₐ[K] Ω) (α : L) (f : Coeff) (rep : Payload.Represents f α)
    {m z : ℕ} (b : Module.Basis (Fin m) K L) (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π) :
    ∃ (j : ℕ) (W : Fin m → Coeff) (V : Fin z → Coeff),
      basisCandidates j = some (List.ofFn W, List.ofFn V) ∧
      ∃ (hw : ∀ i, Payload.value α (W i) = b i)
        (hv : ∀ i, Payload.value α (V i) = (basis i : L)),
        let D := (tableNumberAtlasRep machine L ι α f rep b (fun i => Payload.value α (W i))
          hw basis (fun i => Payload.value α (V i)) hv empty).val
        D.field = f ∧ fieldShape D.field = true ∧
        (∃ h : D.L = L, cast h D.α = α ∧ ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
        ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k := by
  obtain ⟨j,W,V,hj,hw,hv⟩ := basisCandidates_hit α f rep b basis
  exact ⟨j,W,V,hj,hw,hv,
    (tableNumberAtlasRep machine L ι α f rep b (fun i => Payload.value α (W i))
      hw basis (fun i => Payload.value α (V i)) hv empty).property⟩

#print axioms basisAtlas_hit
end Q473Plus.Effect.FiniteProof
