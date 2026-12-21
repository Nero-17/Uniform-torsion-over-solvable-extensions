import Q473HilbertOrbitInj
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem hilbert_classification_from_frame_changes
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) f valid)
    (frames : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Spec (.of F) ⟶ Y),
      ∃ b, Query.holds (data F).c valid ((classes F).embed y b))
    (representatives : ∀ (F : Type) [Field F] [IsAlgClosed F]
      (z : {z : Fin n → F // Query.holds (data F).c valid z}),
      ∃ (i : U.I₀) (x : Spec (.of F) ⟶ U.X i),
        ∃ A : (Fin r → F) ≃ₗ[F] (Fin r → F),
          (classes F).embed ((classes F).point z) (((classes F).frame z).trans A) =
            (data F).read i x)
    (source : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (fun i => U.f i) valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  refine hilbert_classification_from_source_orbits p q f mapBase data valid classes frames ?_ source
  intro F _ _ z
  obtain ⟨i, x, A, hA⟩ := representatives F z
  refine ⟨i, x, ?_⟩
  have horbit := ((classes F).act ((classes F).point z)).change ((classes F).frame z) A
  rw [hA, (classes F).roundtrip z] at horbit
  exact horbit

#print axioms hilbert_classification_from_frame_changes
end Q473Plus.Effect.Payload
