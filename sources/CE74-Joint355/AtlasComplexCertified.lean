import AtlasParamStart
import AtlasJacobianAtlas
import AtlasEmptySmooth
import Q473Plus.Effect.EquationAtlasComplete
import Q473Plus.Effect.AllPatchPoint

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {I : Type} [Fintype I] {b : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (e : Fin b ≃ I) (E : Fin b → List (Formula ℂ (Fin b)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem complexPatchData (r : allPatchRelations π g e E) (i : Fin b)
    (h : ∃ x : Fin b → ℂ, ∀ p ∈ E i, chartExpression x p = 0) :
    Algebra.Smooth ℂ (MvPolynomial (Fin b) ℂ ⧸ equationIdeal (E i)) ∧
      (chartIdealOver ℂ (E i)).IsPrime := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,_,hv,_⟩ := all_patch_point π g e E r i x hx
  let U := g ⁻¹ᵁ coordOpen (e i)
  have hn : Nonempty U := by
    let u := genericPoint (Spec (CommRingCat.of ℂ))
    exact ⟨⟨y u,hv (show u ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) from trivial)⟩⟩
  have hu : IsAffineOpen U := projective_affine g π ⟨e i,hn⟩
  let _ := (baseRing π U).toAlgebra
  have sm : Algebra.Smooth ℂ Γ(X,U) := by
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X,U)))) := by
      rw [← rechart_base hu (RingEquiv.refl _) π (fun _ => rfl)]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  exact ⟨((validJacobianInput_iff_quotient _).mp
    (validJacobianInput (fun j => g.app _ (coordRatio (e j) (e i)))
      (all_chart_generates π g e i) (E i) (r i))).2,
    chart_prime_extension ℂ π g e E r i (chart_extension_domain (Ω := ℂ) π hu)⟩

theorem complexCertifiedAtlas (K : Type) [Field K] [Algebra K ℂ]
    (ref : SimmonsTowsner ℂ) (r : allPatchRelations π g e E) (i : Fin b)
    (live : ∃ x : Fin b → ℂ, ∀ p ∈ E i, chartExpression x p = 0) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ, ∃ T : Fin b → List (Formula K (Fin b ⊕ Fin c)),
    ∃ (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
      (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length →
        Formula K (Fin b ⊕ Fin c))
      (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c)),
      (∀ j, (T j).map (specializeGraphParameter z) = E j) ∧
      holds id (liveJacobianParam T G B D) z ∧ holds id (projectiveParam T i) z := by
  have sm (j : Fin b) : Algebra.Smooth ℂ (MvPolynomial (Fin b) ℂ ⧸ equationIdeal (E j)) := by
    by_cases h : ∃ x : Fin b → ℂ, ∀ p ∈ E j, chartExpression x p = 0
    · exact (complexPatchData π g e E r j h).1
    · exact emptySmooth (E j) h
  obtain ⟨c,z,T,G,B,D,eq,ok⟩ := encodeSmoothAtlas K E sm
  refine ⟨c,z,T,G,B,D,eq,ok,projectiveParam_start ref T i z ?_ ?_ ?_ ?_⟩
  · rw [eq]; exact live
  · simp only [eq]; exact projective_overlap_check ℂ π g e E r
  · simp only [eq]; exact pair_meeting_forward π g e E r
  · intro j
    rw [eq]
    exact fun h => (complexPatchData π g e E r j h).2

#print axioms complexCertifiedAtlas
end Q473Plus.Effect.Atlas.Query
