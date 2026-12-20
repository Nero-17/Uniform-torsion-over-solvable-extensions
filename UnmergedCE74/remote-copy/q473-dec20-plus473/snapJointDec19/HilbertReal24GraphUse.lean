import HilbertReal24Laws
import HilbertInverse

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_regular_group {K : Type} [Field K] [CharZero K]
    {G X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [IsSeparated h] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsIntegral G] [IsIntegral (pullback h h)]
    [IsSeparated (pullback.fst h h ≫ h ≫ s)]
    [QuasiCompact (pullback.fst h h ≫ h ≫ s)] [Smooth (pullback.fst h h ≫ h ≫ s)]
    (refs : SchemeCitations)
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
  letI := hilbert_graph_iso p (pullback.fst h h ≫ h ≫ s) refs lift
  let a := hilbertGraphAdd p third
  have ha : a ≫ h = pullback.fst h h ≫ h :=
    hilbert_graph_add_over p third (pullback.fst h h ≫ h) h base
  have eq : p ≫ a = third := hilbert_graph_add_eq p third
  have both : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Laws a ha e he b ∧
        ∀ x : Point h b, ∃ y : Point h b, sum a ha x y = unitPoint e he b := by
    intro L _ _ b
    obtain ⟨hl, hc, ht, hn⟩ := tests L b
    exact graphTriple24_laws p third a ha eq e he hl hc ht hn
  have laws : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Laws a ha e he b := by
    intro L _ _ b
    exact (both L b).1
  refine ⟨a, ha, eq, ?_, hilbert_inverse_from_points h s a ha e he refs laws ?_⟩
  · intro T _ b
    exact laws_of_geometric a ha e he laws b
  · intro L _ _ b
    exact (both L b).2

end Q473Plus.Effect.Payload.HilbertGroup
