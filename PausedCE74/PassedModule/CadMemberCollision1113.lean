import CadEvaluationResidue1113
namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem member_chart_collision1113 {g d : ℕ} (i : Member g d)
    {A Ω C : Type} [CommRing A] [Algebra ℚ A] [Field Ω]
    (emb : i.K →+* Ω) (v w : A →ₐ[ℚ] i.K)
    (pt : (A →ₐ[ℚ] i.K) → C) (U : Set C)
    (ev : ↥U → A →+* Ω)
    (same : ∀ u : A →ₐ[ℚ] i.K, ∀ h : pt u ∈ U,
      ev ⟨pt u,h⟩ = emb.comp u.toRingHom)
    (hv : pt v ∈ U) (collision : pt v = pt w) :
    v = w ∧ evaluationResidue1113 v = evaluationResidue1113 w ∧
      ∀ r : A, v r ≠ 0 ↔ w r ≠ 0 := by
  have hw : pt w ∈ U := collision ▸ hv
  have e : (⟨pt v,hv⟩ : ↥U) = ⟨pt w,hw⟩ := Subtype.ext collision
  have eq : emb.comp v.toRingHom = emb.comp w.toRingHom :=
    (same v hv).symm.trans ((congrArg ev e).trans (same w hw))
  have h : v = w := by
    ext a
    exact emb.injective (DFunLike.congr_fun eq a)
  subst w
  exact ⟨rfl,rfl,fun _ => Iff.rfl⟩

end Q473Plus.Cad
