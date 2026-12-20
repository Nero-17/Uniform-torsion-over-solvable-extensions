import AtlasSectionLive19
import AtlasOverlapParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas Atlas.Query
open scoped Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] {b c : ℕ}
noncomputable def sectionGate19 (P : Fin b → Prop)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (q : {i // P i} → Query K (Fin c)) : Query K (Fin c) :=
  overlapConj 1 fun i =>
    if h : P i then Query.both (sectionPointQuery (T i) (.coeff 1)) (q ⟨i,h⟩)
    else Query.imp (sectionPointQuery (T i) (.coeff 1)) (.atom (.zero (.coeff 1)))

theorem sectionGate19_iff {L Ω : Type} [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)]
    (y : Fin c → L) (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (patch : allPatchRelations π g (Equiv.refl _)
      (fun j => (T j).map (specializeGraphParameter y)))
    (P : Fin b → Prop) (q : {i // P i} → Query K (Fin c)) :
    Query.holds id (sectionGate19 P T q) (algebraMap L Ω ∘ y) ↔
      (∀ i, P i ↔ Nonempty (g ⁻¹ᵁ coordOpen i)) ∧
      (∀ i, Query.holds id (q i) (algebraMap L Ω ∘ y)) := by
  rw [sectionGate19, overlapConj_base]
  have bad : ¬ Query.holds id ((Query.atom (.zero (.coeff 1)) : Query K (Fin c)))
      (algebraMap L Ω ∘ y) := by
    simp [Query.holds, Test.holds, Formula.poly]
  constructor
  · intro h
    constructor
    · intro i
      specialize h i
      rw [← live_query_iff19 (Ω := Ω) π g y T patch i]
      by_cases hi : P i
      · rw [dif_pos hi,Query.holds] at h
        exact ⟨fun _ => h.1,fun _ => hi⟩
      · rw [dif_neg hi,Query.holds] at h
        exact ⟨fun hp => (hi hp).elim,fun hit => (bad (h hit)).elim⟩
    · rintro ⟨i,hi⟩
      specialize h i
      rw [dif_pos hi,Query.holds] at h
      exact h.2
  · rintro ⟨alive,cert⟩ i
    by_cases hi : P i
    · rw [dif_pos hi,Query.holds]
      exact ⟨(live_query_iff19 π g y T patch i).mpr ((alive i).mp hi),cert ⟨i,hi⟩⟩
    · rw [dif_neg hi,Query.holds]
      intro hit
      exact (hi ((alive i).mpr ((live_query_iff19 π g y T patch i).mp hit))).elim
#print axioms sectionGate19_iff
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
