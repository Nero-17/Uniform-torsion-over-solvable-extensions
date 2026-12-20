import HilbertUniversalImage
import HilbertUniversalFrames

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {X S P T : Scheme.{0}} {h : X ⟶ S} {q : P ⟶ S}
    (i j : X ⟶ P) (hi : i ≫ q = h) (hj : j ≫ q = h)
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)

include ha in
theorem embeddedGraph473_transport {b : T ⟶ S}
    (changeFrame : Point q b ≃ Point q b)
    (compat : ∀ x : Point h b, changeFrame (embeddedPoint473 i hi x) =
      embeddedPoint473 j hj x) (x y z : Point q b) :
    graphTriple24 (embeddedPair473 i hi) (a ≫ i) x y z ↔
    graphTriple24 (embeddedPair473 j hj) (a ≫ j)
      (changeFrame x) (changeFrame y) (changeFrame z) := by
  rw [embeddedGraph473_image i hi a ha, embeddedGraph473_image j hj a ha]
  simp only [← compat, changeFrame.injective.eq_iff]

end
end Q473Plus.Effect.Payload.HilbertGroup

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas HilbertGroup
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

variable {X E P : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {L R : Type} [Field L] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U L R n r orbit) (p : Spec (.of L) ⟶ X)

theorem transitionAt_graph {q : P ⟶ X}
    (i : LiftAt (U := U) p → (E ⟶ P)) (hi : ∀ k, i k ≫ q = u)
    (a : pullback u u ⟶ E) (ha : a ≫ u = pullback.fst u u ≫ u)
    (onPoints : ((Fin r → L) ≃ₗ[L] (Fin r → L)) → (Point q p ≃ Point q p))
    (coordinates : Point u p → D.V (pullback u p))
    (project : (Fin r → L) → Point q p)
    (realize : ∀ k x, project (D.liftedFrame p k (coordinates x)) =
      embeddedPoint473 (i k) (hi k) x)
    (act : ∀ g k w, onPoints g (project (D.liftedFrame p k (coordinates w))) =
      project (g (D.liftedFrame p k (coordinates w))))
    (k l : LiftAt (U := U) p) (x y z : Point q p) :
    graphTriple24 (embeddedPair473 (i k) (hi k)) (a ≫ i k) x y z ↔
      graphTriple24 (embeddedPair473 (i l) (hi l)) (a ≫ i l)
        (onPoints (D.transitionAt p k l) x) (onPoints (D.transitionAt p k l) y)
        (onPoints (D.transitionAt p k l) z) := by
  refine embeddedGraph473_transport (i k) (i l) (hi k) (hi l) a ha _ ?_ x y z
  intro w
  rw [← realize k w, ← realize l w, act]
  simp [transitionAt]

end Q473Plus.Effect.Payload.HilbertReal24Frames
