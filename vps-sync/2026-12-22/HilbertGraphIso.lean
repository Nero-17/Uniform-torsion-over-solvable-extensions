import Q473Plus.Effect.RelativeClassifying

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

variable {G P A S : Scheme.{0}} {K : Type} [Field K] [CharZero K]

theorem hilbert_graph_iso (p : G ⟶ P) (π : P ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsIntegral G] [IsIntegral P] [Smooth π] (refs : SchemeCitations)
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y) : IsIso p := by
  apply classifying_iso p π refs
  intro L _ _ _
  constructor
  · intro a b hab
    have e : a.val ≫ p = b.val ≫ p := congrArg Subtype.val hab
    obtain ⟨x, _, hx⟩ := lift L (b.val ≫ p) (by rw [Category.assoc, b.property])
    exact Subtype.ext ((hx a.val e).trans (hx b.val rfl).symm)
  · intro y
    obtain ⟨x, hx, _⟩ := lift L y.val y.property
    exact ⟨⟨x, by rw [← Category.assoc, hx, y.property]⟩, Subtype.ext hx⟩

noncomputable def hilbertGraphAdd (p : G ⟶ P) [IsIso p] (third : G ⟶ A) : P ⟶ A :=
  inv p ≫ third

theorem hilbert_graph_add_eq (p : G ⟶ P) [IsIso p] (third : G ⟶ A) :
    p ≫ hilbertGraphAdd p third = third := by
  simp [hilbertGraphAdd]

theorem hilbert_graph_add_over (p : G ⟶ P) [IsIso p] (third : G ⟶ A)
    (s : P ⟶ S) (t : A ⟶ S) (base : third ≫ t = p ≫ s) :
    hilbertGraphAdd p third ≫ t = s := by
  rw [← cancel_epi p, ← Category.assoc, hilbert_graph_add_eq, base]

theorem hilbert_graph_addition (p : G ⟶ P) (π : P ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsIntegral G] [IsIntegral P] [Smooth π] (refs : SchemeCitations)
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y)
    (third : G ⟶ A) (s : P ⟶ S) (t : A ⟶ S) (base : third ≫ t = p ≫ s) :
    ∃! add : P ⟶ A, p ≫ add = third ∧ add ≫ t = s := by
  letI := hilbert_graph_iso p π refs lift
  refine ⟨hilbertGraphAdd p third, ⟨hilbert_graph_add_eq p third,
    hilbert_graph_add_over p third s t base⟩, ?_⟩
  intro add h
  exact (cancel_epi p).mp (h.1.trans (hilbert_graph_add_eq p third).symm)

end Q473Plus.Effect.Payload
