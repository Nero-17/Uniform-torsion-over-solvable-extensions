import Q473Plus.Effect.RegularGlue
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)

abbrev globalScalars : Module K Γ(M,⊤) :=
  Module.compHom _ (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)

theorem global_germ (c : K) (s : Γ(M,⊤)) :
    letI := globalScalars π M
    letI := baseField π
    M.presheaf.germ ⊤ (genericPoint X) trivial (c • s) =
      algebraMap K X.functionField c • M.presheaf.germ ⊤ (genericPoint X) trivial s := by
  letI := globalScalars π M
  letI := baseField π
  have eq : baseRing π ⊤ c = π.appTop ((Scheme.ΓSpecIso (.of K)).inv c) := by
    unfold baseRing
    rw [show homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤) = 𝟙 _ from rfl,op_id,X.presheaf.map_id]
    rfl
  have h := (underlyingModule M).germ_smul (genericPoint X) ⊤ trivial (baseRing π ⊤ c) s
  change M.presheaf.germ ⊤ (genericPoint X) trivial (baseRing π ⊤ c • s) =
    algebraMap K X.functionField c • M.presheaf.germ ⊤ (genericPoint X) trivial s at h
  rw [eq] at h
  exact h

theorem global_independent [Fintype J] (V : X.Opens)
    (f : SheafOfModules.over M V ≅ SheafOfModules.unit _) (hv : genericPoint X ∈ V)
    (s : J → Γ(M,⊤)) (a : J → X.functionField)
    (ha : ∀ j, M.presheaf.germ ⊤ (genericPoint X) trivial (s j) =
      a j • M.presheaf.germ V _ hv (frameOfIso M V f)) :
    letI := globalScalars π M
    letI := baseField π
    LinearIndependent K a → LinearIndependent K s := by
  letI := globalScalars π M
  letI := baseField π
  intro li
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro g h
  apply li
  apply generic_cancel M V f hv
  have e := congrArg (M.presheaf.germ ⊤ (genericPoint X) trivial) h
  rw [map_sum,map_zero] at e
  simp_rw [global_germ π M,ha,smul_smul] at e
  simp only [Algebra.smul_def,Finset.sum_smul,zero_smul]
  exact e
end
end Q473Plus.Effect.Payload
