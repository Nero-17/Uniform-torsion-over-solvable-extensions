import Q473Plus.Effect.SmoothAtlasBranches
import Q473Plus.Effect.PiecewiseCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {P : Ranked K → Prop} {a : Subtype P}
theorem handles.openImageCount (F : GeometricFamily K) (U : F.X.Opens) (V : F.B.Opens)
    (e : U ≤ F.π ⁻¹ᵁ V) {p q r : Strata (Smaller (measure P) a)}
    (base : handles a (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩) p)
    (smooth : handles a (F.openImage U V e) q)
    (residual : handles a (F.overHitComplement U V) r) :
    handles a F (.add p (.add q r)) := by
  apply handles.three base smooth residual
  intro k hk
  rcases F.threePieceSamples U V k hk with hb | ⟨i,j,eq,hi,hj⟩
  · exact Or.inl hb
  refine Or.inr ⟨i,j,eq,?_,Or.inr hj⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · exact Or.inl h
  exact Or.inr (F.occurs_openImage U V e h hi)
#print axioms handles.openImageCount
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
