import HilbertUniversalEval

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {E Y : Scheme.{0}} {L : Type} [Field L] {n r : ℕ}
    (u : E ⟶ Y)
    (code : (Spec (.of L) ⟶ Y) → ((Fin r → L) ≃ₗ[L] (Fin r → L)) → Fin n → L)

noncomputable def readSemantic24 (T : Scheme.{0}) (a : T ⟶ E) (s : T ⟶ Spec (.of L))
    (b : (Fin r → L) ≃ₗ[L] (Fin r → L)) : Fin n → L := by
  classical
  exact if h : ∃! y : Spec (.of L) ⟶ Y, a ≫ u = s ≫ y then
    code (Classical.choose (ExistsUnique.exists h)) b else 0

theorem readSemantic24_iso {T T' : Scheme.{0}} (e : T ≅ T') (a : T' ⟶ E)
    (s : T' ⟶ Spec (.of L)) (b : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    readSemantic24 u code T' a s b =
      readSemantic24 u code T (e.hom ≫ a) (e.hom ≫ s) b := by
  have eq : (fun y : Spec (.of L) ⟶ Y => (e.hom ≫ a) ≫ u = (e.hom ≫ s) ≫ y) =
      (fun y : Spec (.of L) ⟶ Y => a ≫ u = s ≫ y) := by
    funext y
    exact propext (by simp only [Category.assoc, cancel_epi])
  let get (P : (Spec (.of L) ⟶ Y) → Prop) : Fin n → L := by
    classical
    exact if h : ∃! y, P y then code (Classical.choose (ExistsUnique.exists h)) b else 0
  exact congrArg get eq.symm

theorem readSemantic24_fibre (y : Spec (.of L) ⟶ Y)
    (z : Y ⟶ E) (hz : z ≫ u = 𝟙 Y) :
    readSemantic24 u code _ (pullback.fst u y) (pullback.snd u y) = code y := by
  have hz' : (y ≫ z) ≫ u = (𝟙 _) ≫ y := by simp [Category.assoc, hz]
  let j := pullback.lift (y ≫ z) (𝟙 _) hz'
  have hj : j ≫ pullback.snd u y = 𝟙 _ := pullback.lift_snd _ _ _
  have h : ∃! t : Spec (.of L) ⟶ Y, pullback.fst u y ≫ u = pullback.snd u y ≫ t := by
    refine ⟨y, pullback.condition, ?_⟩
    intro t ht
    have h' := congrArg (fun f => j ≫ f) (ht.symm.trans pullback.condition)
    simpa only [← Category.assoc, hj, Category.id_comp] using h'
  funext b
  unfold readSemantic24
  rw [dif_pos h]
  exact congrArg (fun t => code t b)
    (h.unique (Classical.choose_spec (ExistsUnique.exists h)) pullback.condition)

end Q473Plus.Effect.Payload
