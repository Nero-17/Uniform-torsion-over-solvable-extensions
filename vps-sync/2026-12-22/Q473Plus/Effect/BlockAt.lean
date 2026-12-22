import Q473Plus.Effect.LatticeSheaf
import Q473Plus.Effect.GenericLattice
import Q473Plus.Effect.OpenBlockCoord
import Q473Plus.Effect.BlockTransition
import Q473Plus.Effect.DifferentialAffineFrames
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {k I : Type} [Field k] [Fintype I] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k))
structure BlockPatch (x : X) where
  U : X.Opens
  mem : x ∈ U
  aff : IsAffineOpen U
  r : ℕ
  basis : letI := (baseRing π U).toAlgebra
          Module.Basis (Fin r) Γ(X,U) (KaehlerDifferential k Γ(X,U))
variable {π} {x y : X}
instance (P : BlockPatch π x) : Nonempty P.U := ⟨⟨x,P.mem⟩⟩
def BlockPatch.atMem (P : BlockPatch π x) (h : y ∈ P.U) : BlockPatch π y :=
  ⟨P.U,h,P.aff,P.r,P.basis⟩
def BlockPatch.frame (P : BlockPatch π x) :
    letI := baseField π
    Module.Basis (Fin P.r) X.functionField (KaehlerDifferential k X.functionField) :=
  letI := baseField π
  letI := (baseRing π P.U).toAlgebra
  letI : IsScalarTower k Γ(X,P.U) X.functionField := affine_base_tower π
  letI := functionField_isFractionRing_of_isAffineOpen X P.U P.aff
  overlapBasis X.functionField (nonZeroDivisors Γ(X,P.U)) P.basis
def BlockPatch.lattice (P : BlockPatch π x) (n m : I → ℕ) :=
  letI := baseField π
  Submodule.span (imageRing π P.U).toSubring (Set.range (blockBasis n m P.frame))

theorem BlockPatch.change (P : BlockPatch π x) (Q : BlockPatch π y) (h : Q.U ≤ P.U) (n m : I → ℕ) :
    letI := baseField π
    Submodule.span (imageRing π Q.U).toSubring (Set.range (blockBasis n m P.frame)) ≤ Q.lattice n m := by
  let _ := baseField π
  exact block_transition_le _ n m Q.frame P.frame (open_block_coord π P.aff Q.aff h P.basis Q.basis)

theorem BlockPatch.restrict (P : BlockPatch π x) (Q : BlockPatch π y) (h : Q.U ≤ P.U) (n m : I → ℕ) :
    letI := baseField π
    ∀ v ∈ P.lattice n m, v ∈ Q.lattice n m := by
  let _ := baseField π
  intro v hv
  apply P.change Q h n m
  induction hv using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    obtain ⟨t,ht⟩ := a.property
    have ha : a.val ∈ (imageRing π Q.U).toSubring := by
      refine ⟨X.presheaf.map (homOfLE h).op t,?_⟩
      exact (ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE h) (genericPoint X)
        (((genericPoint_spec X).mem_open_set_iff Q.U.isOpen).mpr (by simpa using (inferInstance : Nonempty Q.U)))) t).trans ht
    exact Submodule.smul_mem _ (⟨a.val,ha⟩ : (imageRing π Q.U).toSubring) hb

variable (π) [Smooth π]
theorem BlockPatch.around (x : X) (W : X.Opens) (hw : x ∈ W) :
    ∃ P : BlockPatch π x, P.U ≤ W := by
  obtain ⟨A,aa,hx,sub⟩ := exists_isAffineOpen_mem_and_subset hw
  obtain ⟨t,ht,std⟩ := section_refinement π aa
  rw [← ht] at hx
  obtain ⟨r,mr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let V := X.basicOpen r.val
  have ne : Nonempty V := (std r).1
  have av : IsAffineOpen V := (std r).2.1
  let _ := baseField π
  let _ := (baseRing π V).toAlgebra
  have st : Algebra.IsStandardSmooth k Γ(X,V) := (std r).2.2
  have := affine_base_tower π (V := V)
  have := functionField_isFractionRing_of_isAffineOpen X _ av
  obtain ⟨ι,σ,_,_,Q,e,_⟩ := standard_generic_basis (R := Γ(X,V)) (K := k) X.functionField
  exact ⟨⟨V,mr,av,_,chartDifferentials Q e⟩,(X.basicOpen_le r.val).trans sub⟩

variable (n m : I → ℕ)
def blockAt (x : X) : letI := baseField π
    AddSubgroup (differentialBlocks k X.functionField n m) :=
  letI := baseField π
  { carrier := {v | ∃ P : BlockPatch π x, v ∈ P.lattice n m}
    zero_mem' := by
      obtain ⟨P,_⟩ := BlockPatch.around π x ⊤ trivial
      exact ⟨P,Submodule.zero_mem _⟩
    add_mem' := by
      rintro v w ⟨P,hp⟩ ⟨Q,hq⟩
      obtain ⟨R,h⟩ := BlockPatch.around π x (P.U ⊓ Q.U) ⟨P.mem,Q.mem⟩
      exact ⟨R,Submodule.add_mem _ (P.restrict R (h.trans inf_le_left) n m v hp)
        (Q.restrict R (h.trans inf_le_right) n m w hq)⟩
    neg_mem' := by
      rintro v ⟨P,hp⟩
      refine ⟨P,?_⟩
      have hs := (P.lattice n m).smul_mem (-1 : (imageRing π P.U).toSubring) hp
      change (-1 : X.functionField) • v ∈ P.lattice n m at hs
      have eq : (-1 : X.functionField) • v = -v := by
        apply eq_neg_of_add_eq_zero_left
        calc
          _ = (-1 : X.functionField) • v + (1 : X.functionField) • v := by rw [one_smul]
          _ = 0 := by rw [← add_smul, neg_add_cancel,zero_smul]
      rw [eq] at hs
      exact hs }

theorem mem_blockAt (x : X) : letI := baseField π
    ∀ v, v ∈ blockAt π n m x ↔ ∃ P : BlockPatch π x, v ∈ P.lattice n m := fun _ => Iff.rfl

theorem BlockPatch.mem_blockAt {π : X ⟶ Spec (CommRingCat.of k)} [Smooth π]
    (P : BlockPatch π x) (h : y ∈ P.U) : letI := baseField π
    ∀ v ∈ P.lattice n m, v ∈ blockAt π n m y :=
  fun _ hv => ⟨P.atMem h,hv⟩

theorem blockAt_stable : letI := baseField π
    ∀ (U : X.Opens) (h : genericPoint X ∈ U) (r : Γ(X,U)) (x : X), x ∈ U →
      ∀ v ∈ blockAt π n m x, (X.presheaf.germ U _ h r : X.functionField) • v ∈ blockAt π n m x := by
  let _ := baseField π
  rintro U h r x hx v ⟨P,hp⟩
  obtain ⟨Q,hq⟩ := BlockPatch.around π x (U ⊓ P.U) ⟨hx,P.mem⟩
  have g := hq.trans inf_le_left
  have hr : (X.presheaf.germ U _ h r : X.functionField) ∈ (imageRing π Q.U).toSubring :=
    ⟨X.presheaf.map (homOfLE g).op r,ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE g)
      (genericPoint X) (((genericPoint_spec X).mem_open_set_iff Q.U.isOpen).mpr
        (by simpa using (inferInstance : Nonempty Q.U)))) r⟩
  exact ⟨Q,(Q.lattice n m).smul_mem (⟨_,hr⟩ : (imageRing π Q.U).toSubring)
    (P.restrict Q (hq.trans inf_le_right) n m v hp)⟩

def tensorLattices : letI := baseField π
    Lattices X (differentialBlocks k X.functionField n m) :=
  letI := baseField π
  ⟨blockAt π n m,blockAt_stable π n m⟩

theorem blockAt_generic : letI := baseField π
    ∀ v, ∃ U : X.Opens, genericPoint X ∈ U ∧ ∀ x ∈ U, v ∈ blockAt π n m x := by
  classical
  let _ := baseField π
  intro v
  obtain ⟨P,_⟩ := BlockPatch.around π (genericPoint X) ⊤ trivial
  let L := fun W : X.Opens => {w | ∀ x ∈ W, w ∈ blockAt π n m x}
  suffices ∃ W : X.Opens, W ≤ P.U ∧ genericPoint X ∈ W ∧ v ∈ L W by
    obtain ⟨W,_,hw,hv⟩ := this
    exact ⟨W,hw,hv⟩
  apply generic_lattice_surjective L P.U P.mem (blockBasis n m P.frame) _ v
  intro W le hw c x hx
  apply AddSubgroup.sum_mem
  intro i _
  exact blockAt_stable π n m W hw (c i) x hx _
    (P.mem_blockAt n m (le hx) _ (Submodule.subset_span (Set.mem_range_self i)))
#print axioms tensorLattices
#print axioms blockAt_generic

end
end Q473Plus.Effect.Degree
