import HilbertReal24BothLocal
import HilbertReal24Proper

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_regular_group_proper_local {K : Type} [Field K] [CharZero K]
    {G X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [IsProper h] [IsProper (p ≫ pullback.fst h h ≫ h)]
    [IsSeparated s] [QuasiCompact s]
    [Smooth (p ≫ pullback.fst h h ≫ h ≫ s)] [Smooth (pullback.fst h h ≫ h ≫ s)]
    (refs : SchemeCitations) (U : (pullback h h).OpenCover.{0})
    [∀ i, IrreducibleSpace (U.X i)]
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ pullback h h),
      y ≫ pullback.fst h h ≫ h ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! u : Spec (.of L) ⟶ G, u ≫ p = y)
    (tests : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      (∀ x : Point h b, graphTriple24 p third (unitPoint e he b) x x) ∧
      (∀ x y z : Point h b, graphTriple24 p third x y z → graphTriple24 p third y x z) ∧
      (∀ x y z u v w : Point h b, graphTriple24 p third x y u →
        graphTriple24 p third y z v → graphTriple24 p third u z w → graphTriple24 p third x v w) ∧
      (∀ x : Point h b, ∃ y : Point h b, graphTriple24 p third x y (unitPoint e he b))) :
    ∃ a : pullback h h ⟶ X, ∃ ha : a ≫ h = pullback.fst h h ≫ h,
      p ≫ a = third ∧
      (∀ (T : Scheme.{0}) [IsReduced T] (b : T ⟶ S), Laws a ha e he b) ∧
      ∃ n : X ⟶ X, ∃ hn : n ≫ h = h,
        pullback.lift (𝟙 X) n ((Category.id_comp h).trans hn.symm) ≫ a = h ≫ e := by
  have hp : IsProper p :=
    graph24_proper p (p ≫ pullback.fst h h ≫ h) (pullback.fst h h ≫ h) rfl
  refine graphTriple24_regular_group_both_local h s p third base e he refs U ?_ lift tests
  intro inst
  have hs := shear24_proper h (hilbertGraphAdd p third)
    (hilbert_graph_add_over p third (pullback.fst h h ≫ h) h base)
  infer_instance

#print axioms graphTriple24_regular_group_proper_local
end Q473Plus.Effect.Payload.HilbertGroup
