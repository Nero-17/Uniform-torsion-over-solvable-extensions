import SearchFieldSplit

namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes

set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem splitFibreWithConstantProjections {K : Type} [Field K] (A : GeometricFamily K)
    (refs : SchemeReferences)
    (schnell : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (split : ∀ (b : Spec (CommRingCat.of ℂ) ⟶ A.B)
      {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)] (U : X.Opens) [Nonempty U]
      (i : U.toScheme ⟶ A.X) (eq : i ≫ A.π = (U.ι ≫ t) ≫ b)
      [IsImmersion (pullback.lift i (U.ι ≫ t) eq)] (n : ℕ), 0 < n →
      topologicalKrullDim X = n →
      letI := baseField t
      ∃ (J : Type) (_ : Finite J), ∃ F : J → IntermediateField ℂ X.functionField,
        (∀ j, F j = ⊥ ∨ GeneralType ℂ (F j)) ∧ iSup F = ⊤) : A.FibreAt ℂ := by
  classical
  apply splitFibreAt A refs schnell
  intro b X _ t _ _ I _ g _ U _ i eq _ dim hd hdim
  letI := baseField t
  obtain ⟨J, hJ, F, gt, gen⟩ := split b t g U i eq dim hd hdim
  letI : Finite J := hJ
  letI := Fintype.ofFinite {j : J // F j ≠ ⊥}
  let e := Fintype.equivFin {j : J // F j ≠ ⊥}
  refine ⟨_, fun k => F (e.symm k).val, fun k =>
    (gt _).resolve_left (e.symm k).property, top_unique ?_⟩
  rw [← gen]
  refine iSup_le fun j => ?_
  by_cases h : F j = ⊥
  · rw [h]
    exact bot_le
  · have hle := le_iSup (fun k => F (e.symm k).val) (e ⟨j, h⟩)
    simpa only [Equiv.symm_apply_apply] using hle
#print axioms splitFibreWithConstantProjections
end Q473Plus.Effect.Degree
