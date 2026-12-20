import AtlasSection21Model
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] {p c m r : ℕ}

theorem SectionTest21.recover (test : SectionTest21 K r p m c) (z : Fin c → L)
    (R : Fin r → Type) [∀ j, CommRing (R j)] [∀ j, IsDomain (R j)] [∀ j, Algebra L (R j)]
    (x : ∀ j, Fin p → R j) (full : ∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤)
    (rel : ∀ j, relations (x j) ((test.E j).map (specializeGraphParameter z)))
    (pass : Query.holds id test.query (algebraMap L Ω ∘ z)) :
    ∃ D₀ : ∀ j, Module.Basis (Fin m) (R j) (KaehlerDifferential L (R j)),
      ∀ j l, D₀ j l = D L (R j) (x j (test.f j l)) := by
  rw [SectionTest21.query,Query.holds] at pass
  have frames := pass.2
  rw [overlapConj_base] at frames
  choose D₀ hd using fun j => frameTest19_realize z (test.E j) (test.f j)
    (test.V j) (test.B j) (test.A j) (x j) (full j) (rel j) (frames j)
  exact ⟨D₀,hd⟩
#print axioms SectionTest21.recover
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
