import Q473HilbertShearGroup
import HilbertReduced

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_swap_diagram {K : Type} [Field K] [CharZero K]
    {G X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [IsProper h] [IsProper (p ≫ pullback.fst h h ≫ h)]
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
      ∀ swap : pullback h h ⟶ pullback h h,
        swap ≫ pullback.fst h h = pullback.snd h h →
        swap ≫ pullback.snd h h = pullback.fst h h →
        swap ≫ a = a ∧ p ≫ swap ≫ a = third := by
  obtain ⟨a, ha, eq, n, hn, groups⟩ :=
    graphTriple24_point_groups h s p third base e he refs U func tests
  refine ⟨a, ha, eq, ?_⟩
  intro swap hf hs
  letI : AlgebraicGeometry.IsReduced (pullback h h) :=
    Q473Plus.Effect.RankTables.smoothReduced (pullback.fst h h ≫ h ≫ s)
  let b := pullback.fst h h ≫ h
  let x : Point h b := ⟨pullback.fst h h, rfl⟩
  let y : Point h b := ⟨pullback.snd h h, pullback.condition.symm⟩
  obtain ⟨g, hg⟩ := groups (pullback h h) b
  letI : AddCommGroup (Point h b) := g
  have comm : sum a ha y x = sum a ha x y :=
    (hg.1 y x).symm.trans ((add_comm y x).trans (hg.1 x y))
  have ls : pullback.lift y.val x.val (y.property.trans x.property.symm) = swap := by
    apply pullback.hom_ext
    · simpa only [pullback.lift_fst] using hf.symm
    · simpa only [pullback.lift_snd] using hs.symm
  have li : pullback.lift x.val y.val (x.property.trans y.property.symm) =
      𝟙 (pullback h h) := by
    apply pullback.hom_ext <;> simp [x, y]
  have hc := congrArg Subtype.val comm
  change pullback.lift y.val x.val (y.property.trans x.property.symm) ≫ a =
    pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ a at hc
  rw [ls, li, Category.id_comp] at hc
  exact ⟨hc, by rw [hc, eq]⟩

#print axioms graphTriple24_swap_diagram
end Q473Plus.Effect.Payload.HilbertGroup
