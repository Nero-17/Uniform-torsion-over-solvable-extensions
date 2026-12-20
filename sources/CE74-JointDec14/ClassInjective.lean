import ClassOrbitIff
import HilbertOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}

theorem HilbertReal24ClassOrbit.injective_glued {F : Type} [Field F]
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)} (C : HilbertReal24ClassOrbit D f valid)
    (g : X ⟶ Y) (restrict : ∀ i, U.f i ≫ g = f i)
    (unique : ∀ i j (a : Spec (.of F) ⟶ U.X i) (b : Spec (.of F) ⟶ U.X j),
      Query.holds D.c orbit (Sum.elim (D.read i a) (D.read j b)) →
      a ≫ U.f i = b ≫ U.f j) :
    Function.Injective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  intro x y h
  obtain ⟨i, a, rfl⟩ := hilbert_lift_field_point U x
  obtain ⟨j, b, rfl⟩ := hilbert_lift_field_point U y
  change (a ≫ U.f i) ≫ g = (b ≫ U.f j) ≫ g at h
  rw [Category.assoc, Category.assoc, restrict, restrict] at h
  apply unique
  exact (C.orbit_iff_point ⟨_, C.legal i a⟩ ⟨_, C.legal j b⟩).mpr
    ((C.localClass i a).trans (h.trans (C.localClass j b).symm))

end Q473Plus.Effect.Payload
