import AtlasSourceAway
import CommonSourceIso
import CommonSourceTable
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
theorem sourceAffine {K A F : Type} [Field K] [Algebra K ℂ]
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Field F] [Algebra A F]
    [Algebra ℂ F] [IsScalarTower ℂ A F] [IsFractionRing A F]
    {m b c : ℕ} (P : List (Formula K (Fin m))) (x : Fin m → A)
    (full : Algebra.adjoin ℂ (Set.range x) = ⊤) (rel : relations x (baseEquations ℂ P))
    (E : List (Formula K (Fin b ⊕ Fin c))) (z : Fin c → ℂ)
    (σ : affineEquations (E.map (specializeGraphParameter z)) →ₐ[ℂ] F)
    (inj : Function.Injective σ) :
    ∃ h : A, h ≠ 0 ∧ ∀ f : Formula K (Fin (m+c)),
      chartExpression x (tensorFormula z f) = h →
      ∃ t : affineEquations (E.map (specializeGraphParameter z)) →ₐ[ℂ]
        affineEquations ((sourceParamTable P f).map (specializeGraphParameter z)),
        Function.Injective t := by
  classical
  obtain ⟨y,hy,_⟩ := affineEquations_data (E.map (specializeGraphParameter z))
  obtain ⟨h,hn,lift⟩ := sourceAway (A := A) y hy σ inj
  refine ⟨h,hn,?_⟩
  intro f hf
  rw [sourceParamTable_spec]
  obtain ⟨u,hu⟩ := lift (Localization.Away h)
  have hs := principal_relations x full _ rel (tensorFormula z f) h hf
    (principalTuple h x) (fun i => by simp [principalTuple]) (by simp [principalTuple])
  obtain ⟨e⟩ := sourceEquationIso _ _ hs.1 hs.2
  exact ⟨e.symm.toAlgHom.comp u,e.symm.injective.comp hu⟩
#print axioms sourceAffine
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
