import SearchProjection
import Q473Plus.Effect.FixedPower

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K L α : Type} [Field K] [Field L] (family : α → Payload.GeometricFamily K)

theorem projection_from_cut (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {D T : Scheme.{0}}
    (j : D ⟶ pullback ((family a).powers.q fs.length ≫ (family a).t) f) [IsOpenImmersion j]
    (p : D ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z)
    (inside : V fs.length ⊆ pullback.fst ((family a).powers.q fs.length ≫ (family a).t) f ''
      (j '' (p ⁻¹' Zᶜ)))
    (m : ℕ) (hm : (family a).occurs m) :
    sampleCheck (fun x => (family x).occurs) m (.project b fs) := by
  have cut := Payload.fixed_power_open _ f j p t compat Z closed proper cover
  exact projection_sample family a b fs V base fibres
    (fun z hz mem => cut.2.2 z hz (inside mem)) m hm

#print axioms projection_from_cut
end Q473Plus.Effect.FiniteProof
