import HilbertMarkedDecode

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

namespace FineHilbertRepresentation
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n r m N : ℕ} [NeZero N] (valid : Query K (Fin n))
    (read : ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      HilbertMarkInput K z.val r m N)
    (chart : ∀ z, (read z).Full → Σ i : U.I₀, markedPoints (U.f i ≫ p) L)

noncomputable def buildMarked (z : {x : Fin n → L // Query.holds (id : K → K) valid x})
    (h : (read z).Full) : H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  H.fibre (families (chart z h).1) (chart z h).2

theorem classify_buildMarked (z : {x : Fin n → L // Query.holds (id : K → K) valid x})
    (h : (read z).Full) :
    (H.classify _ (H.buildMarked U p families valid read chart z h)).val =
      (chart z h).2.val ≫ H.maps U p families (chart z h).1 :=
  H.naturality (families (chart z h).1) (chart z h).2

theorem classify_decodeMarked (z : {x : Fin n → L // Query.holds (id : K → K) valid x}) :
    (H.classify _ (hilbertMarkedDecode H valid read
      (H.buildMarked U p families valid read chart) z)).val =
      (chart z (read z).full).2.val ≫ H.maps U p families (chart z (read z).full).1 :=
  H.classify_buildMarked U p families valid read chart z (read z).full

end FineHilbertRepresentation
end Q473Plus.Effect.Payload

