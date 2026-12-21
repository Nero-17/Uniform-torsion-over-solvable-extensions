import B1152
namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graph1152_of_geometric_bijection {K : Type} [Field K] [CharZero K]
    {G X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [IsProper h] [IsProper (p ≫ pullback.fst h h ≫ h)]
    [IsSeparated s] [QuasiCompact s]
    [Smooth (p ≫ pullback.fst h h ≫ h ≫ s)] [Smooth (pullback.fst h h ≫ h ≫ s)]
    (refs : SchemeCitations) (U : (pullback h h).OpenCover.{0})
    [∀ i, IrreducibleSpace (U.X i)]
    [IsClosedImmersion (pullback.lift p third base.symm)]
    (bij : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Bijective (fun u : Spec (.of L) ⟶ G => u ≫ p))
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
  refine graph1152_regular_group h s p third base e he refs U ?_ tests
  intro L _ _ b x y
  obtain ⟨u, hu⟩ := (bij L).2 (pullback.lift x.val y.val (x.property.trans y.property.symm))
  change u ≫ p = pullback.lift x.val y.val (x.property.trans y.property.symm) at hu
  have hb : (u ≫ third) ≫ h = b := by
    rw [Category.assoc, base, ← Category.assoc u p, hu,
      ← Category.assoc, pullback.lift_fst, x.property]
  refine ⟨⟨u ≫ third, hb⟩, ⟨u, hu, rfl⟩, ?_⟩
  rintro z ⟨v, hv, hz⟩
  have eq : v = u := (bij L).1 (hv.trans hu.symm)
  subst v
  exact Subtype.ext hz.symm

#print axioms graph1152_of_geometric_bijection
end Q473Plus.Effect.Payload.HilbertGroup
