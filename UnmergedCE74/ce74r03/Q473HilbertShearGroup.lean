import Q473Hilbert1160

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_point_groups {K : Type} [Field K] [CharZero K]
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
      ∃ n : X ⟶ X, n ≫ h = h ∧
      ∀ (T : Scheme.{0}) [IsReduced T] (b : T ⟶ S),
        ∃ group : AddCommGroup (Point h b),
          letI := group
          (∀ x y : Point h b, x + y = sum a ha x y) ∧
          (0 : Point h b) = unitPoint e he b ∧
          ∀ x : Point h b, (-x).val = x.val ≫ n := by
  obtain ⟨a, ha, eq, laws, n, hn, negEq⟩ :=
    graphTriple24_regular_group_from_function_test h s p third base e he refs U func tests
  refine ⟨a, ha, eq, n, hn, ?_⟩
  intro T _ b
  let negPoint : Point h b → Point h b := fun x =>
    ⟨x.val ≫ n, by rw [Category.assoc, hn, x.property]⟩
  have cancel : ∀ x : Point h b, sum a ha (negPoint x) x = unitPoint e he b := by
    intro x
    rw [(laws T b).comm]
    apply Subtype.ext
    have liftEq : pullback.lift x.val (negPoint x).val
        (x.property.trans (negPoint x).property.symm) =
        x.val ≫ pullback.lift (𝟙 X) n ((Category.id_comp h).trans hn.symm) := by
      apply pullback.hom_ext <;> simp [negPoint]
    change pullback.lift x.val (negPoint x).val
      (x.property.trans (negPoint x).property.symm) ≫ a = b ≫ e
    rw [liftEq, Category.assoc, negEq, ← Category.assoc, x.property]
  letI : Zero (Point h b) := ⟨unitPoint e he b⟩
  letI : Add (Point h b) := ⟨sum a ha⟩
  letI : Neg (Point h b) := ⟨negPoint⟩
  let group : AddCommGroup (Point h b) :=
    { add := sum a ha
      zero := unitPoint e he b
      neg := negPoint
      add_assoc := (laws T b).assoc
      add_comm := (laws T b).comm
      zero_add := (laws T b).left
      add_zero := (laws T b).right
      neg_add_cancel := cancel
      nsmul := nsmulRec
      zsmul := zsmulRec }
  exact ⟨group, fun _ _ => rfl, rfl, fun _ => rfl⟩

#print axioms graphTriple24_point_groups
end Q473Plus.Effect.Payload.HilbertGroup

