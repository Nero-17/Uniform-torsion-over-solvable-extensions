import HilbertUniversalEvaluation

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas HilbertGroup
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

variable {L : Type} [Field L] {r : ℕ} {B : Type}

theorem projectiveEvaluationAction473
    (project : {f : (Fin r → L) →ₗ[L] L // f ≠ 0} → B)
    (onto : Function.Surjective project)
    (fibres : ∀ f g, project f = project g ↔ ∃ c : Lˣ, ∀ v, f.val v = (c : L) * g.val v)
    (g : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    ∃ e : B ≃ B, ∀ f, e (project f) = project (evaluationChange g f) := by
  classical
  let move (a : (Fin r → L) ≃ₗ[L] (Fin r → L)) (x : B) :=
    project (evaluationChange a (onto x).choose)
  have rule (a : (Fin r → L) ≃ₗ[L] (Fin r → L)) (f) :
      move a (project f) = project (evaluationChange a f) := by
    apply (fibres _ _).mpr
    obtain ⟨c, hc⟩ := (fibres _ _).mp (onto (project f)).choose_spec
    exact ⟨c, fun v => hc (a.symm v)⟩
  have back (a : (Fin r → L) ≃ₗ[L] (Fin r → L)) (x : B) :
      move a.symm (move a x) = x := by
    obtain ⟨f, rfl⟩ := onto x
    refine (congrArg (move a.symm) (rule a f)).trans ?_
    refine (rule a.symm (evaluationChange a f)).trans ?_
    apply congrArg project
    apply Subtype.ext
    ext v
    simp [evaluationChange]
  exact ⟨⟨move g, move g.symm, back g, back g.symm⟩, rule g⟩

end Q473Plus.Effect.Payload.HilbertReal24Frames
