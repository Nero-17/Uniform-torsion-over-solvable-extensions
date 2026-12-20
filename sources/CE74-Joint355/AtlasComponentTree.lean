import AtlasMinimalCover
import AtlasFinitePieces
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry

theorem atlasComponentTree {K S : Type} [Field K] [CommRing S] [IsNoetherianRing S]
    (b : Ranked K) (e : b.family.X ≅ Spec (CommRingCat.of S))
    (pieces : ∀ q : Ideal S, q ∈ minimalPrimes S →
      ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨b,trivial⟩),
        handles ⟨b,trivial⟩ {b.family with total :=
          b.family.total ∩ e.hom ⁻¹' (PrimeSpectrum.zeroLocus (q : Set S))} p ∧
        ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  classical
  let h := Atlas.Query.atlas_minimal_finite S
  letI : Fintype ↥(minimalPrimes S) := h.fintype
  choose p valid children using (fun q : ↥(minimalPrimes S) => pieces q.val q.property)
  let T := fun q : ↥(minimalPrimes S) =>
    b.family.total ∩ e.hom ⁻¹' (PrimeSpectrum.zeroLocus (q.val : Set S))
  refine atlasFiniteTree b Finset.univ T p (fun q _ => valid q) ?_ (fun q _ => children q)
  intro z _ x
  let a : PrimeSpectrum S := e.hom (x.val (IsLocalRing.closedPoint K))
  haveI : a.asIdeal.IsPrime := a.isPrime
  obtain ⟨q,hq,le⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal S) ≤ a.asIdeal from bot_le)
  exact ⟨⟨q,hq⟩,Finset.mem_univ _,x.property.2,le⟩

#print axioms atlasComponentTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
