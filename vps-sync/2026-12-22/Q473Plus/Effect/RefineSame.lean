import Q473Plus.Effect.BlockAt
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Spec (CommRingCat.of k)}
open KaehlerDifferential in
private theorem map_trans {R S F : Type} [CommRing R] [CommRing S] [Field F]
    [Algebra k R] [Algebra k S] [Algebra k F] [Algebra R S] [Algebra R F] [Algebra S F]
    [IsScalarTower k R S] [IsScalarTower k R F] [IsScalarTower k S F] [IsScalarTower R S F]
    (x : KaehlerDifferential k R) :
    KaehlerDifferential.map k k R F x = KaehlerDifferential.map k k S F (KaehlerDifferential.map k k R S x) := by
  have hm : x ∈ Submodule.span R (Set.range (D k R)) := by rw [span_range_derivation]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [map_D,map_D,map_D,IsScalarTower.algebraMap_apply R S F]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul a x _ hx =>
    rw [map_smul, map_smul, hx]
    conv_rhs => rw [← IsScalarTower.algebraMap_smul S a]
    rw [map_smul, ← IsScalarTower.algebraMap_smul F a, ← IsScalarTower.algebraMap_smul F (algebraMap R S a), IsScalarTower.algebraMap_apply R S F]

theorem BlockPatch.refine_same {x : X} (P : BlockPatch π x) (W : X.Opens) (h : x ∈ W) :
    letI := baseField π
    ∃ Q : BlockPatch π x, Q.U ≤ P.U ⊓ W ∧ ∃ e : Fin P.r ≃ Fin Q.r, ∀ i, P.frame i = Q.frame (e i) := by
  let _ := baseField π
  obtain ⟨s,sw,hx⟩ := P.aff.exists_basicOpen_le (⟨x,h⟩ : W) P.mem
  let V := X.basicOpen s
  have g : V ≤ P.U := X.basicOpen_le s
  have ne : Nonempty V := ⟨⟨x,hx⟩⟩
  have av : IsAffineOpen V := P.aff.basicOpen s
  let _ := (baseRing π P.U).toAlgebra
  let _ := (baseRing π V).toAlgebra
  let f := (X.presheaf.map (homOfLE g).op).hom
  let _ := f.toAlgebra
  have st : IsScalarTower k Γ(X,P.U) Γ(X,V) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change baseRing π V a = f (baseRing π P.U a)
    unfold baseRing f
    simp only [CommRingCat.hom_comp,RingHom.comp_apply]
    conv_rhs => rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  have compat : IsScalarTower Γ(X,P.U) Γ(X,V) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun a => (ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE g) (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
        (by simpa using (show Nonempty V from inferInstance)))) a).symm
  have loc := P.aff.isLocalization_of_eq_basicOpen s (homOfLE g) rfl
  let b := overlapBasis Γ(X,V) (Submonoid.powers s) P.basis
  let Q : BlockPatch π x := ⟨V,hx,av,P.r,b⟩
  refine ⟨Q,le_inf g sw,Equiv.refl _,fun i => ?_⟩
  have t1 : IsScalarTower k Γ(X,P.U) X.functionField := affine_base_tower π
  have t2 : IsScalarTower k Γ(X,V) X.functionField := affine_base_tower π
  have := functionField_isFractionRing_of_isAffineOpen X P.U P.aff
  have := functionField_isFractionRing_of_isAffineOpen X V av
  change overlapBasis X.functionField (nonZeroDivisors Γ(X,P.U)) P.basis i =
    overlapBasis X.functionField (nonZeroDivisors Γ(X,V)) b i
  simp only [b,overlapBasis,Module.Basis.ofIsLocalizedModule_apply]
  exact map_trans (S := Γ(X,V)) (P.basis i)
#print axioms BlockPatch.refine_same

