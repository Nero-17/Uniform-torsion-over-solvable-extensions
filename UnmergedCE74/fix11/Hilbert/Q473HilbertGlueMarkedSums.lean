import Q473Hilbert1160
import HilbertReduced
import HilbertGlue

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_glue_marked_sums {K : Type} [Field K] [CharZero K]
    {G X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [Smooth h] [IsProper h] [IsProper (p ≫ pullback.fst h h ≫ h)]
    [Smooth s] [IsSeparated s] [QuasiCompact s]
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
      ∀ (V : S.OpenCover.{0}) (r : ℕ)
        (m : ∀ i, Fin r → Point h (V.f i)),
      (∀ i j k, pullback.fst (V.f i) (V.f j) ≫ (m i k).val =
        pullback.snd (V.f i) (V.f j) ≫ (m j k).val) →
      ∃ M : Fin r → Point h (𝟙 S),
        (∀ i k, V.f i ≫ (M k).val = (m i k).val) ∧
        (∀ i k, graphTriple24 p third (unitPoint e he (V.f i)) (m i k) (m i k)) ∧
        ∀ i k l, V.f i ≫ (sum a ha (M k) (M l)).val =
          (sum a ha (m i k) (m i l)).val := by
  obtain ⟨a, ha, eq, laws, _⟩ :=
    graphTriple24_regular_group_from_function_test h s p third base e he refs U func tests
  refine ⟨a, ha, eq, ?_⟩
  intro V r m compat
  have marks : ∀ k, ∃ x : Point h (𝟙 S), ∀ i, V.f i ≫ x.val = (m i k).val := by
    intro k
    obtain ⟨g, ⟨hg, hOver⟩, _⟩ := hilbert_glue_over V (𝟙 S) h
      (fun i => (m i k).val) (fun i j => compat i j k)
      (fun i => (m i k).property.trans (Category.comp_id _).symm)
    exact ⟨⟨g, hOver⟩, hg⟩
  choose M hM using marks
  refine ⟨M, fun i k => hM k i, ?_, ?_⟩
  · intro i k
    have hp : IsProper p :=
      graph24_proper p (p ≫ pullback.fst h h ≫ h) (pullback.fst h h ≫ h) rfl
    letI : IsIso p := by
      apply graph24_local_top p (pullback.fst h h ≫ h ≫ s) refs U
      intro L _ _ _ y _
      exact graphTriple24_unique_lift p third base (func L) y
    apply (graphTriple24_iff p third a ha eq _ _ _).mpr
    haveI : AlgebraicGeometry.IsReduced (V.X i) := by
      letI : AlgebraicGeometry.IsReduced S := by
        exact Q473Plus.Effect.RankTables.smoothReduced s
      exact isReduced_of_isOpenImmersion (V.f i)
    exact (laws (V.X i) (V.f i)).left (m i k)
  · intro i k l
    change V.f i ≫ pullback.lift (M k).val (M l).val ((M k).property.trans (M l).property.symm) ≫ a =
      pullback.lift (m i k).val (m i l).val ((m i k).property.trans (m i l).property.symm) ≫ a
    rw [← Category.assoc]
    apply congrArg (fun t => t ≫ a)
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, hM]

#print axioms graphTriple24_glue_marked_sums
end Q473Plus.Effect.Payload.HilbertGroup

