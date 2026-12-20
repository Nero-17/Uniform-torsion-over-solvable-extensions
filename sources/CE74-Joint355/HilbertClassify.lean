import Q473Plus.Effect.RelativeClassifying

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

/-- A chart representative carries all ordered markings. The last test quantifies
over base points, so several different frames over one point are allowed. -/
structure MarkedPresentationTest {A B : Type*} (f : A → B) where
  ChartPoint : Type
  Presentation : Type
  base : ChartPoint → A
  cover : Function.Surjective base
  data : ChartPoint → Presentation
  classify : Presentation → B
  framed : Function.Surjective classify
  equivalent : Presentation → Presentation → Prop
  comparison : ∀ p q, equivalent p q ↔ classify p = classify q
  localClass : ∀ x, f (base x) = classify (data x)
  test : ∀ p, ∃! a, ∃ x, base x = a ∧ equivalent (data x) p

theorem MarkedPresentationTest.bijective {A B : Type*} {f : A → B}
    (h : MarkedPresentationTest f) : Function.Bijective f := by
  constructor
  · intro a b eq
    obtain ⟨x,rfl⟩ := h.cover a
    obtain ⟨y,rfl⟩ := h.cover b
    obtain ⟨c,_,unique⟩ := h.test (h.data y)
    have hx : h.equivalent (h.data x) (h.data y) :=
      (h.comparison _ _).mpr ((h.localClass x).symm.trans (eq.trans (h.localClass y)))
    have hy : h.equivalent (h.data y) (h.data y) := (h.comparison _ _).mpr rfl
    exact (unique _ ⟨x,rfl,hx⟩).trans (unique _ ⟨y,rfl,hy⟩).symm
  · intro b
    obtain ⟨p,rfl⟩ := h.framed b
    obtain ⟨a,⟨x,rfl,hx⟩,_⟩ := h.test p
    exact ⟨h.base x,(h.localClass x).trans ((h.comparison _ _).mp hx)⟩

theorem marked_presentation_iso {X Y : Scheme.{0}} {K : Type} [Field K] [CharZero K]
    (f : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f] [IsIntegral X] [IsIntegral Y]
    [Smooth π] (refs : SchemeCitations)
    (charts : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (MarkedPresentationTest (fun g : {g : Spec (.of L) ⟶ X //
          g ≫ f ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))} =>
        (⟨g.val ≫ f, by rw [Category.assoc, g.property]⟩ :
          {g : Spec (.of L) ⟶ Y // g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))})))) :
    IsIso f := by
  apply classifying_iso f π refs
  intro L _ _ _
  obtain ⟨h⟩ := charts L
  exact h.bijective

end Q473Plus.Effect.Payload
