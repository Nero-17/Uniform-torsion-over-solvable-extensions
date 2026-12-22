import Q473Plus.Effect.HitComplement
import Q473Plus.Effect.ClosedChild
import Q473Plus.Effect.SpreadDimension
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {k : Type} [Field k]
theorem hit_dim_from_restricted (F : GeometricFamily k) (U : F.X.Opens) (V : F.B.Opens)
    {r : ℕ} (bound : ∀ b ∈ V, topologicalKrullDim
      ↥(Subtype.val ⁻¹' (U : Set F.X)ᶜ : Set ↥(F.π ⁻¹' {b})) < r)
    (b : (F.overHitComplement (U ⊓ F.π ⁻¹ᵁ V) V).B) :
    topologicalKrullDim ↥((F.overHitComplement (U ⊓ F.π ⁻¹ᵁ V) V).π ⁻¹' {b}) < r := by
  let W := U ⊓ F.π ⁻¹ᵁ V
  let G : GeometricFamily k := {F with base := V, total := (W : Set F.X)ᶜ}
  let T := G.openBase V.isOpen
  let i := (G.totalIdeal W.isOpen.isClosed_compl).subschemeι
  refine lt_of_le_of_lt ((open_fiber_dim T (i ≫ G.π) b).trans
    (G.closed_fibre_dim i (G.totalIdeal_range W.isOpen.isClosed_compl).le (T.ι b))) ?_
  have hb : T.ι b ∈ V := b.property
  have eq : (Subtype.val ⁻¹' G.total : Set ↥(F.π ⁻¹' {T.ι b})) =
      (Subtype.val ⁻¹' (U : Set F.X)ᶜ : Set ↥(F.π ⁻¹' {T.ι b})) := by
    ext x
    have hx : F.π x.val = T.ι b := x.property
    change ¬ (x.val ∈ U ∧ F.π x.val ∈ V) ↔ x.val ∉ U
    rw [hx, and_iff_left hb]
  change topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(F.π ⁻¹' {T.ι b})) < r
  rw [eq]
  exact bound _ hb
#print axioms hit_dim_from_restricted
end Q473Plus.Effect.Payload.GeometricFamily
