import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
noncomputable section
namespace Q473.CE74.CoherentGraph2574
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {R : CommRingCat.{u}}

theorem tildeMono (R : CommRingCat.{u}) : (tilde.functor R).PreservesMonomorphisms where
  preserves {M N} f hf := by
    have inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
    constructor
    intro Z a b h
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    apply Subtype.ext
    funext y
    apply LocalizedModule.map_injective y.1.asIdeal.primeCompl f.hom inj
    exact congrArg (fun k : Z ⟶ tilde N => (k.app U x).val y) h

theorem tildeLeftExact (R : CommRingCat.{u}) : PreservesFiniteLimits (tilde.functor R) := by
  letI := tildeMono R
  letI : (tilde.functor R).PreservesHomology :=
    (tilde.functor R).preservesHomology_of_preservesMonos_and_cokernels
  exact (tilde.functor R).preservesFiniteLimits_of_preservesHomology

def finiteChart (F : (Spec R).Modules) : Prop :=
  ∃ M : ModuleCat.{u} R, Module.Finite R M ∧ Nonempty ((tilde.functor R).obj M ≅ F)

variable {X : Scheme.{u}}

/-- On a locally Noetherian scheme it suffices to check the finite module
description on affine opens. The chosen presentation may depend on the chart. -/
def coherent (F : X.Modules) : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (j : Spec A ⟶ X) [IsOpenImmersion j],
    finiteChart ((restrictFunctor j).obj F)

theorem coherent_kernel {F G : X.Modules} (f : F ⟶ G)
    (hF : coherent F) [G.IsQuasicoherent] : coherent (kernel f) := by
  intro A hA j hj
  let T := tilde.functor A
  let J := restrictFunctor j
  haveI : PreservesFiniteLimits T := tildeLeftExact A
  haveI : PreservesFiniteLimits J := by
    letI : J.Additive := by
      constructor
      intro M N a b
      apply Scheme.Modules.hom_ext
      intro U
      rfl
    letI : J.PreservesMonomorphisms := by
      constructor
      intro M N u hu
      constructor
      intro Z a b hab
      apply Scheme.Modules.hom_ext
      intro U
      let E := (CategoryTheory.evaluation _ Ab).obj (Opposite.op (j ''ᵁ U))
      haveI : PreservesLimitsOfSize.{0,0} (toPresheaf X) :=
        preservesSmallestLimits_of_preservesLimits (toPresheaf X)
      haveI : PreservesLimitsOfSize.{0,0} E :=
        preservesSmallestLimits_of_preservesLimits
          ((CategoryTheory.evaluation _ Ab).obj (Opposite.op (j ''ᵁ U)))
      haveI : Mono u := hu
      haveI : Mono ((J.map u).app U) :=
        inferInstanceAs (Mono (E.map ((toPresheaf X).map u)))
      apply (cancel_mono ((J.map u).app U)).mp
      exact congrArg (fun t : Z ⟶ J.obj N => t.app U) hab
    letI : J.PreservesHomology := J.preservesHomology_of_preservesMonos_and_cokernels
    exact J.preservesFiniteLimits_of_preservesHomology
  obtain ⟨M, hM, ⟨e⟩⟩ := hF A j
  have hG : (tilde.functor A).essImage (J.obj G) := by
    rw [essImage_tilde]
    change ((restrictFunctor j).obj G).IsQuasicoherent
    infer_instance
  obtain ⟨N, ⟨d⟩⟩ := hG
  let l : M ⟶ N := T.preimage (e.hom ≫ J.map f ≫ d.inv)
  let iso : kernel (T.map l) ≅ kernel (J.map f) := by
    refine kernel.mapIso _ _ e d ?_
    unfold l
    rw [T.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  letI : Module.Finite A M := hM
  refine ⟨ModuleCat.of A l.hom.ker, ?_, ⟨?_⟩⟩
  · exact inferInstanceAs (Module.Finite A l.hom.ker)
  · exact T.mapIso (ModuleCat.kernelIsoKer l).symm ≪≫
      PreservesKernel.iso T l ≪≫ iso ≪≫ (PreservesKernel.iso J f).symm

theorem coherent_cokernel {F G : X.Modules} (f : F ⟶ G)
    (hF : coherent F) (hG : coherent G) : coherent (cokernel f) := by
  intro A hA j hj
  let T := tilde.functor A
  let J := restrictFunctor j
  obtain ⟨M, _, ⟨e⟩⟩ := hF A j
  obtain ⟨N, hN, ⟨d⟩⟩ := hG A j
  let l : M ⟶ N := T.preimage (e.hom ≫ J.map f ≫ d.inv)
  let iso : cokernel (T.map l) ≅ cokernel (J.map f) := by
    refine cokernel.mapIso _ _ e d ?_
    unfold l
    rw [T.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  letI : Module.Finite A N := hN
  refine ⟨ModuleCat.of A (N ⧸ LinearMap.range l.hom), ?_, ⟨?_⟩⟩
  · exact inferInstanceAs (Module.Finite A (N ⧸ LinearMap.range l.hom))
  · exact T.mapIso (ModuleCat.cokernelIsoRangeQuotient l).symm ≪≫
      PreservesCokernel.iso T l ≪≫ iso ≪≫ (PreservesCokernel.iso J f).symm

theorem coherent_difference {F G : X.Modules} (u v : F ⟶ G)
    (hF : coherent F) [G.IsQuasicoherent] : coherent (kernel (u - v)) :=
  coherent_kernel _ hF

end Q473.CE74.CoherentGraph2574
#print axioms Q473.CE74.CoherentGraph2574.coherent_kernel
#print axioms Q473.CE74.CoherentGraph2574.coherent_cokernel