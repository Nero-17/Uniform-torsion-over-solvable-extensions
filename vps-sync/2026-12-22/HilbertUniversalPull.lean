import HilbertFineMap

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

set_option maxHeartbeats 800000

/-- The fibre of a pulled-back universal scheme, with the original map to
the universal scheme and the original field projection both retained. -/
theorem universalPull {E Y T S : Scheme.{0}} (u : E ⟶ Y) (g : T ⟶ Y)
    (z : S ⟶ T) (y : S ⟶ Y) (hy : y = z ≫ g) :
    ∃ e : pullback (pullback.snd u g) z ≅ pullback u y,
      e.hom ≫ pullback.fst u y =
        pullback.fst (pullback.snd u g) z ≫ pullback.fst u g ∧
      e.hom ≫ pullback.snd u y = pullback.snd (pullback.snd u g) z := by
  subst y
  let f := pullback.fst (pullback.snd u g) z
  let s := pullback.snd (pullback.snd u g) z
  let a := pullback.fst u (z ≫ g)
  let b := pullback.snd u (z ≫ g)
  have hs : f ≫ pullback.snd u g = s ≫ z := pullback.condition
  have ha : a ≫ u = (b ≫ z) ≫ g := by
    rw [Category.assoc]
    exact pullback.condition
  let i : pullback (pullback.snd u g) z ⟶ pullback u (z ≫ g) :=
    pullback.lift (f ≫ pullback.fst u g) s (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.assoc])
  let j : pullback u (z ≫ g) ⟶ pullback (pullback.snd u g) z :=
    pullback.lift (pullback.lift a (b ≫ z) ha) b (by rw [pullback.lift_snd])
  have ij : i ≫ j = 𝟙 _ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [i, j, a, b, f, s]
      · simp only [i, j, a, b, f, s, Category.assoc, Category.id_comp,
          pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        exact hs.symm
    · simp [i, j, b, s]
  have ji : j ≫ i = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [i, j, a, b, f, s]
  exact ⟨⟨i, j, ij, ji⟩, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem universalChartFibre {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p)) (a : hilbertChartPoints U p L) :
    ∃ e : pullback (pullback.snd u (H.maps U p families a.1)) a.2.val ≅
        pullback u (H.classify _ (H.fibre (families a.1) a.2)).val,
      e.hom ≫ pullback.fst _ _ =
        pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
          pullback.fst u (H.maps U p families a.1) ∧
      e.hom ≫ pullback.snd _ _ =
        pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val :=
  universalPull u (H.maps U p families a.1) a.2.val _
    (H.naturality (families a.1) a.2)

end Q473Plus.Effect.Payload.FineHilbertRepresentation
