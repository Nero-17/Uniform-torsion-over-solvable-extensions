import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace Q473Plus.Cad

theorem normalEmbeddingOrbit {F E Ω : Type} [Field F] [Field E] [Field Ω]
    [Algebra F E] [Algebra F Ω] [Normal F Ω]
    (u v : E →ₐ[F] Ω) :
    ∃ σ : Ω ≃ₐ[F] Ω, ∀ x, σ (u x) = v x := by
  let e := u.equivFieldRange.symm.trans v.equivFieldRange
  refine ⟨e.liftNormal Ω, fun x => ?_⟩
  have h := e.liftNormal_commutes Ω (u.equivFieldRange x)
  have he : e (u.equivFieldRange x) = v.equivFieldRange x := by
    unfold e
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rw [he] at h
  exact h

theorem absoluteEmbeddingOrbit {F E : Type} [Field F] [Field E]
    [Algebra F E] (u v : E →ₐ[F] AlgebraicClosure F) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ.toAlgHom.comp u = v := by
  obtain ⟨σ, h⟩ := normalEmbeddingOrbit u v
  exact ⟨σ, AlgHom.ext h⟩

end Q473Plus.Cad
