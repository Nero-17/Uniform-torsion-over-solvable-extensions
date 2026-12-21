import SamplesPolarCover212

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
theorem HilbertPolarGeometry.wordTransport215 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertPolarGeometry (L := L) H u U p families r valid orbit D)
    (j : ℕ) (zs ts : Fin j → Fin n → L) :
    (∀ a, Query.holds (id : K → K) orbit (Sum.elim (zs a) (ts a))) ↔
      ∃ B C : Fin j → Matrix (Fin r) (Fin r) L,
        ∀ a, B a * C a = 1 ∧ C a * B a = 1 ∧
          Query.holds (id : K → K) valid (zs a) ∧
          Query.holds (id : K → K) valid (ts a) ∧
          hilbertPush (fun v => (B a).mulVec v) (w.read (zs a)) = w.read (ts a) := by
  constructor
  · intro h
    choose B C spec using fun a => (w.orbitTest (zs a) (ts a)).mp (h a)
    exact ⟨B,C,spec⟩
  · rintro ⟨B,C,h⟩ a
    exact (w.orbitTest _ _).mpr ⟨B a,C a,h a⟩

#print axioms HilbertPolarGeometry.wordTransport215
end Q473Plus.Effect.Payload
