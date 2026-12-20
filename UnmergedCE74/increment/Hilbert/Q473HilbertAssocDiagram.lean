import Q473HilbertShearGroup
import HilbertReduced

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_assoc_diagram {K : Type} [Field K] [CharZero K]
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
      let q := pullback.fst h h ≫ h
      let f := pullback.fst q h
      let b := f ≫ q
      let x : Point h b := ⟨f ≫ pullback.fst h h, Category.assoc _ _ _⟩
      let y : Point h b := ⟨f ≫ pullback.snd h h, by
        unfold b q
        exact (Category.assoc _ _ _).trans (congrArg (fun t => f ≫ t) (pullback.condition (f := h) (g := h)).symm)⟩
      let z : Point h b := ⟨pullback.snd q h, pullback.condition.symm⟩
      (sum a ha (sum a ha x y) z).val = (sum a ha x (sum a ha y z)).val := by
  obtain ⟨a, ha, eq, n, hn, groups⟩ :=
    graphTriple24_point_groups h s p third base e he refs U func tests
  refine ⟨a, ha, eq, ?_⟩
  let q := pullback.fst h h ≫ h
  let f := pullback.fst q h
  letI : Smooth f := by unfold f; infer_instance
  letI : AlgebraicGeometry.IsReduced (pullback q h) :=
    Q473Plus.Effect.RankTables.smoothReduced (f ≫ pullback.fst h h ≫ h ≫ s)
  let b := f ≫ q
  obtain ⟨g, hg⟩ := groups (pullback q h) b
  letI : AddCommGroup (Point h b) := g
  have assoc : ∀ x y z : Point h b,
      (sum a ha (sum a ha x y) z).val = (sum a ha x (sum a ha y z)).val := by
    intro x y z
    apply congrArg Subtype.val
    simp only [← hg.1, add_assoc]
  exact assoc ⟨f ≫ pullback.fst h h, Category.assoc _ _ _⟩
    ⟨f ≫ pullback.snd h h, by
      unfold b q
      exact (Category.assoc _ _ _).trans (congrArg (fun t => f ≫ t) (pullback.condition (f := h) (g := h)).symm)⟩
    ⟨pullback.snd q h, pullback.condition.symm⟩

#print axioms graphTriple24_assoc_diagram
end Q473Plus.Effect.Payload.HilbertGroup
