import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.SchemeCitations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] {P : Ranked K → Prop}

theorem atlas_avoid_projection (a : Subtype P) (n : ℕ)
    {L I : Type} [Field L] [NumberField L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :
    ∃ Z : Set T, IsClosed Z ∧ Zᶜ.Nonempty ∧
      (∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ → y (IsLocalRing.closedPoint L) ∈ Z) ∧
      let U := pullback.fst (a.val.family.powers.q n ≫ a.val.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧ ∀ c : ProjectionChecks P a n, c.V n ⊆ U → c.avoids = true := by
  obtain ⟨Z,closed,miss,cover⟩ :=
    atlas_nondense_of_citations t g empty solvers citations hd dimension general ext
  have proper : Zᶜ.Nonempty := ⟨genericPoint T,miss⟩
  have h := fixed_power_open _ f j p t compat Z closed proper cover
  refine ⟨Z,closed,proper,cover,h.1,h.2.1,?_⟩
  intro c sub
  apply c.avoid_iff.mpr
  intro z hz mem
  exact h.2.2 z hz (sub mem)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
