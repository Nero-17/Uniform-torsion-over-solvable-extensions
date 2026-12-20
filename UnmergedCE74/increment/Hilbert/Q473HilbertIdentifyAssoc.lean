import Q473HilbertAssocDiagram

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_identify_assoc {K : Type} [Field K] [CharZero K]
    {G X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [Smooth h] [IsProper h] [IsProper (p ≫ pullback.fst h h ≫ h)]
    [IsSeparated s] [QuasiCompact s]
    [Smooth (p ≫ pullback.fst h h ≫ h ≫ s)] [Smooth (pullback.fst h h ≫ h ≫ s)]
    (refs : SchemeCitations) (U : (pullback h h).OpenCover.{0})
    [∀ i, IrreducibleSpace (U.X i)]
    [Mono (pullback.lift p third base.symm)]
    (func : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      ∀ x y : Point h b, ∃! z : Point h b, graphTriple24 p third x y z)
    (tests : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      (∀ x : Point h b, graphTriple24 p third (unitPoint e he b) x x) ∧
      (∀ x y z : Point h b, graphTriple24 p third x y z → graphTriple24 p third y x z) ∧
      (∀ x y z u v w : Point h b, graphTriple24 p third x y u →
        graphTriple24 p third y z v → graphTriple24 p third u z w → graphTriple24 p third x v w) ∧
      (∀ x : Point h b, ∃ y : Point h b, graphTriple24 p third x y (unitPoint e he b))) :
    ∃ a : pullback h h ⟶ X, ∃ ha : a ≫ h = pullback.fst h h ≫ h,
      p ≫ a = third ∧
      IsIso p ∧
      (∀ (T : Scheme.{0}) (b : T ⟶ S) (x y z : Point h b),
        graphTriple24 p third x y z ↔ sum a ha x y = z) ∧
      let q := pullback.fst h h ≫ h
      let f := pullback.fst q h
      let b := f ≫ q
      let x : Point h b := ⟨f ≫ pullback.fst h h, Category.assoc _ _ _⟩
      let y : Point h b := ⟨f ≫ pullback.snd h h, by
        unfold b q
        exact (Category.assoc _ _ _).trans (congrArg (fun t => f ≫ t) (pullback.condition (f := h) (g := h)).symm)⟩
      let z : Point h b := ⟨pullback.snd q h, pullback.condition.symm⟩
      (sum a ha (sum a ha x y) z).val = (sum a ha x (sum a ha y z)).val := by
  have hp : IsProper p :=
    graph24_proper p (p ≫ pullback.fst h h ≫ h) (pullback.fst h h ≫ h) rfl
  letI : IsIso p := by
    apply graph24_local_top p (pullback.fst h h ≫ h ≫ s) refs U
    intro L _ _ _ y _
    exact graphTriple24_unique_lift p third base (func L) y
  obtain ⟨a, ha, eq, assoc⟩ :=
    graphTriple24_assoc_diagram h s p third base e he refs U func tests
  exact ⟨a, ha, eq, inferInstance, fun _ _ x y z =>
    graphTriple24_iff p third a ha eq x y z, assoc⟩

#print axioms graphTriple24_identify_assoc
end Q473Plus.Effect.Payload.HilbertGroup
