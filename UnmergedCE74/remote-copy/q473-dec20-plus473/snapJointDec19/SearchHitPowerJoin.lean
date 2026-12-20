import SearchHitChecked
import CommonHitCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5200

theorem HitPowerData.checked {a : Ranked K} [Algebra K ℂ]
    (h : HitPowerData a) (ref : SimmonsTowsner (AlgebraicClosure K))
    (sourceIrr : ∀ (n : ℕ) (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L],
      IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t)
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
    (targetIrr : ∀ (b : ℕ) (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [DecidableEq L] [Encodable L] [FiniteDimensional K L]
      (H : Fin b → List (Formula L (Fin b))) (α : L) (field : Coeff)
      (rep : Payload.Represents field α) (ticket : ℕ),
      equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true →
      GeometricallyIrreducible (equationBase H)) :
    ∃ n, CheckedGraphAt a n := by
  cases h with
  | chart n c b m model z E w C base x hx P hp f G cov total realize =>
    exact ⟨n,powerMap_hit_checked (a := a) (n := n) model z E w C base x hx P hp f G cov total
      ref realize (sourceIrr n) (targetIrr b)⟩
#print axioms HitPowerData.checked
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
