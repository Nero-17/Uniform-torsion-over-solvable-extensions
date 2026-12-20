import HilbertUniversalPull
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HilbertFibreCode
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} {r n : ℕ}
    (u : E ⟶ Y)
    (f : markedPoints q L → ((Fin r → L) ≃ₗ[L] (Fin r → L)) → Fin n → L)

noncomputable def readPoint {A : Type} (p : A → Prop) : Option A := by
  classical
  exact if h : ∃! x, p x then some h.exists.choose else none

theorem readPoint_eq {A : Type} (p : A → Prop) (a : A)
    (ha : p a) (uniq : ∀ x, p x → x = a) : readPoint p = some a := by
  have h : ∃! x, p x := ⟨a, ha, uniq⟩
  unfold readPoint
  rw [dif_pos h, uniq _ h.exists.choose_spec]

noncomputable def encode (T : Scheme.{0}) (s : T ⟶ E) (t : T ⟶ Spec (.of L))
    (b : (Fin r → L) ≃ₗ[L] (Fin r → L)) : Fin n → L :=
  ((readPoint (fun y : markedPoints q L => s ≫ u = t ≫ y.val)).map (fun y => f y b)).getD 0

theorem invariant {T T' : Scheme.{0}} (e : T ≅ T') (s : T' ⟶ E)
    (t : T' ⟶ Spec (.of L)) (b : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    encode u f T' s t b = encode u f T (e.hom ≫ s) (e.hom ≫ t) b := by
  have h : (fun y : markedPoints q L => (e.hom ≫ s) ≫ u = (e.hom ≫ t) ≫ y.val) =
      (fun y : markedPoints q L => s ≫ u = t ≫ y.val) := by
    funext y
    apply propext
    rw [Category.assoc, Category.assoc, cancel_epi]
  unfold encode
  rw [h]

theorem onFibre (zero : Y ⟶ E) (hz : zero ≫ u = 𝟙 Y)
    (y : markedPoints q L) (b : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    encode u f _ (pullback.fst u y.val) (pullback.snd u y.val) b = f y b := by
  let z := pullback.lift (y.val ≫ zero) (𝟙 _) (show (y.val ≫ zero) ≫ u = 𝟙 _ ≫ y.val by
    rw [Category.assoc, hz, Category.comp_id, Category.id_comp])
  have uniq : ∀ x : markedPoints q L,
      pullback.fst u y.val ≫ u = pullback.snd u y.val ≫ x.val → x = y := by
    intro x hx
    apply Subtype.ext
    have h := congrArg (fun a => z ≫ a) (hx.symm.trans pullback.condition)
    simpa only [z, pullback.lift_snd_assoc, Category.id_comp] using h
  unfold encode
  rw [readPoint_eq _ y pullback.condition uniq]
  rfl

#print axioms onFibre
end HilbertFibreCode
end Q473Plus.Effect.Payload
