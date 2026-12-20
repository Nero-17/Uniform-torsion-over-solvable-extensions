import HilbertReal24ClassOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

theorem HilbertReal24ClassOrbit.onto
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)} (C : HilbertReal24ClassOrbit D f valid)
    (codes : Function.Surjective C.point)
    (representatives : ∀ z : {z : Fin n → F // Query.holds D.c valid z},
      ∃ (i : U.I₀) (x : Spec (.of F) ⟶ U.X i),
        Query.holds D.c orbit (Sum.elim z.val (D.read i x)))
    (g : X ⟶ Y) (restrict : ∀ i, U.f i ≫ g = f i) :
    Function.Surjective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  intro y
  obtain ⟨z, hz⟩ := codes y
  obtain ⟨i, x, hx⟩ := representatives z
  refine ⟨x ≫ U.f i, ?_⟩
  change (x ≫ U.f i) ≫ g = y
  rw [Category.assoc, restrict i]
  exact (C.localClass i x).symm.trans
    ((C.reflectPoint z ⟨_, C.legal i x⟩ hx).symm.trans hz)

end Q473Plus.Effect.Payload
