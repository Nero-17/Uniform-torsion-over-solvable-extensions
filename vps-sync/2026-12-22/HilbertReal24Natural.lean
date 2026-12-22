import HilbertUniversalEval

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

variable {L : Type} [Field L] {E P : Scheme.{0}} {r n : ℕ}
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (pull : ∀ {S T : Scheme.{0}}, (S ⟶ T) → (V T →ₗ[L] V S))

/-- Keep the two structural images and the evaluations of the whole frame
at the same probe. This allows a common reader for labelled relations. -/
noncomputable def hilbertFrameSamples (T : Scheme.{0}) (a : T ⟶ E) (s : T ⟶ Spec (.of L))
    (b : V T ≃ₗ[L] (Fin r → L)) :
    Set ((P ⟶ E) × (P ⟶ Spec (.of L)) × ((Fin r → L) → V P)) :=
  Set.range fun x : P ⟶ T => (x ≫ a, x ≫ s, fun w => pull x (b.symm w))

theorem hilbert_real24_natural
    (comp : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (v : V C),
      pull (f ≫ g) v = pull f (pull g v))
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (fac : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (v : V T'),
      sections e v = pull e.hom v)
    (reader : Set ((P ⟶ E) × (P ⟶ Spec (.of L)) × ((Fin r → L) → V P)) →
      Fin n → L)
    {T T' : Scheme.{0}} (e : T ≅ T') (a : T' ⟶ E) (s : T' ⟶ Spec (.of L))
    (b : V T ≃ₗ[L] (Fin r → L)) :
    reader (hilbertFrameSamples V pull T' a s ((sections e).trans b)) =
      reader (hilbertFrameSamples V pull T (e.hom ≫ a) (e.hom ≫ s) b) := by
  apply congrArg reader
  let left := fun x : P ⟶ T' =>
    (x ≫ a, x ≫ s, fun w => pull x (((sections e).trans b).symm w))
  let right := fun x : P ⟶ T =>
    (x ≫ e.hom ≫ a, x ≫ e.hom ≫ s, fun w => pull x (b.symm w))
  have he : ∀ x : P ⟶ T, left (x ≫ e.hom) = right x := by
    intro x
    dsimp only [left, right]
    rw [Category.assoc, Category.assoc]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext w
    change pull (x ≫ e.hom) ((sections e).symm (b.symm w)) = pull x (b.symm w)
    rw [comp, ← fac e, LinearEquiv.apply_symm_apply]
  change Set.range left = Set.range right
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x ≫ e.inv, ?_⟩
    rw [← he, Category.assoc, e.inv_hom_id, Category.comp_id]
  · rintro ⟨x, rfl⟩
    exact ⟨x ≫ e.hom, he x⟩

end Q473Plus.Effect.Payload
