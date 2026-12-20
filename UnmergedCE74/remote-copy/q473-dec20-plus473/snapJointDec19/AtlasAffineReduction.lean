import AtlasAffinePiece
import AtlasBranchAlternative
import AtlasMinimalCover
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry PrimeSpectrum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem atlasAffineReduction {K R S : Type} [Field K] [CommRing R] [IsDomain R]
    [CommRing S] [IsNoetherianRing S] [Algebra R S] {D : ℕ}
    (dim : topologicalKrullDim (PrimeSpectrum R) ≤ D)
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K))
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (good : (affineSource (CommRingCat.ofHom (algebraMap R S)) t base total).FibreAt ℂ) :
    ∃ s : Finset (Ideal S), (∀ x : PrimeSpectrum S, ∃ q ∈ s, x ∈ zeroLocus (q : Set S)) ∧
    ∀ q ∈ s, ∃ _ : q.IsPrime,
      let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))
      let G := affineSource (CommRingCat.ofHom (algebraMap R (S ⧸ q))) t base (j ⁻¹' total)
      G.FibreAt ℂ ∧ (∀ n, (affineSource (CommRingCat.ofHom (algebraMap R S)) t base
        (total ∩ zeroLocus (q : Set S))).occurs n → G.occurs n) ∧
      ((∃ alg : Algebra (FractionRing R) (FractionRing (S ⧸ q)),
        (algebraMap (S ⧸ q) (FractionRing (S ⧸ q))).comp (algebraMap R (S ⧸ q)) =
        (algebraMap (FractionRing R) (FractionRing (S ⧸ q))).comp (algebraMap R (FractionRing R))) ∨
      (∃ a : R, a ≠ 0 ∧ algebraMap R (S ⧸ q) a = 0 ∧
        Set.range G.π ⊆ zeroLocus ({a} : Set R) ∧
        topologicalKrullDim ↥(zeroLocus ({a} : Set R)) < D)) := by
  classical
  let h := Atlas.Query.atlas_minimal_finite S
  refine ⟨h.toFinset,?_,?_⟩
  · intro x
    haveI : x.asIdeal.IsPrime := x.isPrime
    obtain ⟨q,hq,le⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal S) ≤ x.asIdeal from bot_le)
    exact ⟨q,h.mem_toFinset.mpr hq,le⟩
  · intro q hq
    haveI : q.IsPrime := (h.mem_toFinset.mp hq).1.1
    obtain ⟨prop,lift⟩ := atlasAffinePiece t base total q good
    exact ⟨inferInstance,prop,lift,atlasBranchAlternative (S := S ⧸ q) dim⟩

#print axioms atlasAffineReduction
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
