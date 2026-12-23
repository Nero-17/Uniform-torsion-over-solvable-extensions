import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section
namespace Q473.CE74.MarkedPart
universe u
variable {X A B T : Scheme.{u}} (a : A ⟶ X) [IsOpenImmersion a]
    (b : B ⟶ X) [IsOpenImmersion b] {P Q : X.Modules} (q : P ⟶ Q)

/-- Impose the quotient equation only over the marked open. -/
def equation : P ⟶ (pushforward a).obj ((restrictFunctor a).obj Q) :=
  (restrictAdjunction a).unit.app P ≫ (pushforward a).map ((restrictFunctor a).map q)

theorem equation_app (U : X.Opens) :
    (equation a q).app U =
      P.presheaf.map (homOfLE (a.image_preimage_le U)).op ≫
        q.app (a ''ᵁ (a ⁻¹ᵁ U)) := rfl

theorem unmarked_zero
    (overlap : ∀ U : X.Opens, U ≤ a.opensRange ⊓ b.opensRange → q.app U = 0) :
    (restrictFunctor b).map (equation a q) = 0 := by
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  change (equation a q).app (b ''ᵁ U) = 0
  rw [equation_app, overlap _ (le_inf (a.image_le_opensRange _)
      ((a.image_preimage_le _).trans (b.image_le_opensRange U))), comp_zero] <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem keepKernel {M N : X.Modules} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (restrictFunctor a) := by
  let D := parallelPair f 0
  haveI : ReflectsLimit (D ⋙ restrictFunctor a) (toPresheaf A) :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  haveI : PreservesLimit D (restrictFunctor a ⋙ toPresheaf A) := by
    change PreservesLimit D (toPresheaf X ⋙
      (Functor.whiskeringLeft _ _ Ab).obj a.opensFunctor.op)
    haveI : PreservesLimitsOfSize.{0,0} (toPresheaf X) :=
      preservesSmallestLimits_of_preservesLimits (toPresheaf X)
    haveI : PreservesLimitsOfShape WalkingParallelPair
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj a.opensFunctor.op) :=
      CategoryTheory.whiskeringLeft_preservesLimitsOfShape WalkingParallelPair a.opensFunctor.op
    haveI : PreservesLimitsOfShape WalkingParallelPair (toPresheaf X ⋙
        (Functor.whiskeringLeft _ _ Ab).obj a.opensFunctor.op) :=
      comp_preservesLimitsOfShape _ _
    infer_instance
  exact preservesLimit_of_reflects_of_preserves (restrictFunctor a) (toPresheaf A)

private def restrictKernel {M N : X.Modules} (f : M ⟶ N) :
    (restrictFunctor a).obj (kernel f) ≅ kernel ((restrictFunctor a).map f) := by
  haveI := keepKernel a f
  haveI : (restrictFunctor a).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact PreservesKernel.iso _ _

def markedIso :
    (restrictFunctor a).obj (kernel (equation a q)) ≅
      (restrictFunctor a).obj (kernel q) := by
  refine restrictKernel a (equation a q) ≪≫ ?_ ≪≫ (restrictKernel a q).symm
  refine kernel.mapIso _ _ (Iso.refl _) (asIso ((restrictAdjunction a).counit.app
    ((restrictFunctor a).obj Q))) ?_
  change (restrictFunctor a).map (equation a q) ≫
    (restrictAdjunction a).counit.app _ = 𝟙 _ ≫ (restrictFunctor a).map q
  rw [Category.id_comp]
  exact ((restrictAdjunction a).homEquiv P ((restrictFunctor a).obj Q)).symm_apply_apply
    ((restrictFunctor a).map q)

def unmarkedIso
    (overlap : ∀ U : X.Opens, U ≤ a.opensRange ⊓ b.opensRange → q.app U = 0) :
    (restrictFunctor b).obj (kernel (equation a q)) ≅ (restrictFunctor b).obj P := by
  refine restrictKernel b (equation a q) ≪≫ ?_
  rw [unmarked_zero a b q overlap]
  exact kernelZeroIsoSource

/-- Restrict the comparison on the marked open to the full closed subscheme. -/
def onMarked (i : T ⟶ A) [IsClosedImmersion i] {L : T.Modules}
    (original : (AlgebraicGeometry.Scheme.Modules.pullback i).obj ((restrictFunctor a).obj (kernel q)) ≅ L) :
    (AlgebraicGeometry.Scheme.Modules.pullback i).obj ((restrictFunctor a).obj (kernel (equation a q))) ≅ L :=
  (AlgebraicGeometry.Scheme.Modules.pullback i).mapIso (markedIso a q) ≪≫ original

theorem pieces (cover : a.opensRange ⊔ b.opensRange = ⊤)
    (overlap : ∀ U : X.Opens, U ≤ a.opensRange ⊓ b.opensRange → q.app U = 0) :
    (∀ x : X, x ∈ a.opensRange ∨ x ∈ b.opensRange) ∧
    Nonempty ((restrictFunctor a).obj (kernel (equation a q)) ≅
      (restrictFunctor a).obj (kernel q)) ∧
    Nonempty ((restrictFunctor b).obj (kernel (equation a q)) ≅
      (restrictFunctor b).obj P) := by
  refine ⟨fun x => ?_, ⟨markedIso a q⟩, ⟨unmarkedIso a b q overlap⟩⟩
  change x ∈ a.opensRange ⊔ b.opensRange
  rw [cover]
  exact Set.mem_univ _

end Q473.CE74.MarkedPart
end
#print axioms Q473.CE74.MarkedPart.pieces
#print axioms Q473.CE74.MarkedPart.onMarked
