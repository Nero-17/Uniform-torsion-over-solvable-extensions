import B1224

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem classGlue_geometric_bijective05
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) f valid)
    (cover : ∀ (F : Type) [Field F] [IsAlgClosed F], ∀ a : Spec (.of F) ⟶ X,
      ∃ i, ∃ x : Spec (.of F) ⟶ U.X i, x ≫ U.f i = a)
    (frames : ∀ (F : Type) [Field F] [IsAlgClosed F], ∀ y,
      Nonempty ((classes F).V y ≃ₗ[F] (Fin r → F)))
    (legal : ∀ (F : Type) [Field F] [IsAlgClosed F], ∀ y b,
      Query.holds (data F).c valid ((classes F).embed y b))
    (test : ∀ (F : Type) [Field F] [IsAlgClosed F],
      ∀ z : {z : Fin n → F // Query.holds (data F).c valid z},
      ∃! a : Spec (.of F) ⟶ X, ∃ i, ∃ x : Spec (.of F) ⟶ U.X i,
        x ≫ U.f i = a ∧ Query.holds (data F).c orbit
          (Sum.elim ((data F).read i x) z.val)) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun a : Spec (.of F) ⟶ X => a ≫ g) := by
  obtain ⟨g, ⟨hg,hq⟩, uniq⟩ :=
    hilbert_real24_class_orbit_glue p q f mapBase data valid classes
  refine ⟨g, ⟨hg,hq,?_⟩, fun h hh => uniq h ⟨hh.1,hh.2.1⟩⟩
  intro F _ _
  exact ((classes F).unique_base_iff1224 g hg (cover F) (frames F) (legal F)).mp (test F)

end Q473Plus.Effect.Payload
