import Mathlib
open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.CartierGlue
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {B X : Scheme.{u}} (i : B ⟶ X) (F : X.Modules)
variable {U V : X.affineOpens} (j : ℕ)

def layer (U : X.affineOpens) : Submodule Γ(X,U.1) Γ(F,U.1) :=
  (i.ker.ideal U ^ j) • (⊤ : Submodule Γ(X,U.1) Γ(F,U.1))

theorem frame_iff (s : Γ(X,U.1) ≃ₗ[Γ(X,U.1)] Γ(F,U.1)) (x : Γ(F,U.1)) :
    x ∈ layer i F j U ↔ s.symm x ∈ i.ker.ideal U ^ j := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on (p := fun z => s.symm z ∈ i.ker.ideal U ^ j) hx ?_ ?_
    · intro r hr y _
      rw [_root_.map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro hx
    have e : s.symm x • s 1 = x := by
      rw [← _root_.map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    exact e ▸ Submodule.smul_mem_smul hx (show s 1 ∈ (⊤ : Submodule Γ(X,U.1) Γ(F,U.1)) from trivial)

theorem change_frame (s t : Γ(X,U.1) ≃ₗ[Γ(X,U.1)] Γ(F,U.1)) (x : Γ(F,U.1)) :
    s.symm x ∈ i.ker.ideal U ^ j ↔ t.symm x ∈ i.ker.ideal U ^ j :=
  (frame_iff i F j s x).symm.trans (frame_iff i F j t x)

theorem restrict_mem (h : V ≤ U) {x : Γ(F,U.1)} (hx : x ∈ layer i F j U) :
    F.presheaf.map (homOfLE h).op x ∈ layer i F j V := by
  refine Submodule.smul_induction_on (p := fun z => F.presheaf.map (homOfLE h).op z ∈ layer i F j V) hx ?_ ?_
  · intro r hr y _
    let a : V.1 ⟶ U.1 := homOfLE h
    have e := Ideal.mem_map_of_mem (X.presheaf.map a.op).hom hr
    rw [Ideal.map_pow] at e
    have transport : Ideal.map (X.presheaf.map a.op).hom (i.ker.ideal U) = i.ker.ideal V := i.ker.map_ideal h
    rw [transport] at e
    exact (F.map_smul a r y).symm ▸ Submodule.smul_mem_smul e
      (show F.presheaf.map a.op y ∈ (⊤ : Submodule Γ(X,V.1) Γ(F,V.1)) from trivial)
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem descending (U : X.affineOpens) : layer i F (j+1) U ≤ layer i F j U := by
  exact Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ j)) le_rfl

def adjacent (U : X.affineOpens) := Submodule.inclusion (descending i F j U)

def quotient (U : X.affineOpens) :=
  (layer i F (j+1) U).mkQ.comp (layer i F j U).subtype

theorem adjacent_res (h : V ≤ U) (x : layer i F (j+1) U) :
    F.presheaf.map (homOfLE h).op (adjacent i F j U x).val =
    (adjacent i F j V ⟨_, restrict_mem i F (j+1) h x.property⟩).val := rfl

theorem quotient_res (h : V ≤ U) (x y : layer i F j U)
    (he : quotient i F j U x = quotient i F j U y) :
    quotient i F j V ⟨_, restrict_mem i F j h x.property⟩ =
      quotient i F j V ⟨_, restrict_mem i F j h y.property⟩ := by
  have hm : x.val - y.val ∈ layer i F (j+1) U := (Submodule.Quotient.eq (layer i F (j+1) U)).mp he
  apply (Submodule.Quotient.eq (layer i F (j+1) V)).mpr
  have e := restrict_mem i F (j+1) h hm
  rw [map_sub] at e
  exact e

variable {ι : Type*} (W : ι → X.affineOpens) (cover : ⊤ ≤ ⨆ k, (W k).1)
include cover in
theorem glue (x : ∀ k, layer i F j (W k))
    (hx : TopCat.Presheaf.IsCompatible F.presheaf (fun k => (W k).1) (fun k => (x k).val)) :
    ∃! z : Γ(F,⊤), ∀ k,
      F.presheaf.map (homOfLE (show (W k).1 ≤ ⊤ from le_top)).op z = (x k).val :=
  TopCat.Sheaf.existsUnique_gluing' ⟨F.presheaf, F.isSheaf⟩
    (fun k => (W k).1) ⊤ (fun _ => homOfLE le_top) cover (fun k => (x k).val) hx

def globalLayer := {z : Γ(F,⊤) // ∀ k,
  F.presheaf.map (homOfLE (show (W k).1 ≤ ⊤ from le_top)).op z ∈ layer i F j (W k)}

def globalAdjacent (z : globalLayer i F (j+1) W) : globalLayer i F j W :=
  ⟨z.val, fun k => descending i F j (W k) (z.property k)⟩

def globalQuotient (z : globalLayer i F j W) :=
  fun k => quotient i F j (W k) ⟨_, z.property k⟩

theorem quotient_kernel (z : globalLayer i F j W) :
    (∀ k, globalQuotient i F j W z k = 0) ↔
      ∃ y : globalLayer i F (j+1) W, globalAdjacent i F j W y = z := by
  constructor
  · intro hz
    exact ⟨⟨z.val, fun k => (Submodule.Quotient.mk_eq_zero _).mp (hz k)⟩, rfl⟩
  · rintro ⟨y, rfl⟩ k
    exact (Submodule.Quotient.mk_eq_zero _).mpr (y.property k)

open CategoryTheory.Limits Opposite

def containsAffine (N : SheafOfModules.Submodule F) : Prop :=
  ∀ A : X.affineOpens, ∀ z ∈ layer i F j A, z ∈ N.toSubmodule.obj (op A.1)

def generated : SheafOfModules.Submodule F :=
  sInf {N | containsAffine i F j N}

theorem affine_mem (A : X.affineOpens) {z : Γ(F,A.1)}
    (hz : z ∈ layer i F j A) :
    z ∈ (generated i F j).toSubmodule.obj (op A.1) := by
  unfold generated
  rw [SheafOfModules.Submodule.toSubmodule_sInf, PresheafOfModules.Submodule.sInf_obj]
  simp only [Submodule.mem_iInf]
  rintro _ ⟨N, hN, rfl⟩
  exact (show containsAffine i F j N from hN) A z hz

theorem generated_le : generated i F (j+1) ≤ generated i F j := by
  unfold generated
  apply sInf_le
  intro A z hz
  exact affine_mem i F j A (descending i F j A hz)

abbrev powerSheaf : X.Modules := (generated i F j).toSheafOfModules

def inclusion : powerSheaf i F (j+1) ⟶ powerSheaf i F j :=
  ⟨PresheafOfModules.Submodule.homOfLE
    (SheafOfModules.Submodule.le_iff.mp (generated_le i F j))⟩

def projection : powerSheaf i F j ⟶ cokernel (inclusion i F j) :=
  cokernel.π (inclusion i F j)

def chart (A : X.affineOpens) (x : layer i F j A) :
    Γ(powerSheaf i F j,A.1) :=
  ⟨x.val, affine_mem i F j A x.property⟩

theorem inclusion_chart (A : X.affineOpens) (x : layer i F (j+1) A) :
    (inclusion i F j).app A.1 (chart i F (j+1) A x) =
      chart i F j A (adjacent i F j A x) := rfl

theorem projection_chart (A : X.affineOpens) (x y : layer i F j A)
    (h : quotient i F j A x = quotient i F j A y) :
    (projection i F j).app A.1 (chart i F j A x) =
      (projection i F j).app A.1 (chart i F j A y) := by
  have hm : x.val - y.val ∈ layer i F (j+1) A :=
    (Submodule.Quotient.eq (layer i F (j+1) A)).mp h
  have hzero : inclusion i F j ≫ projection i F j = 0 := cokernel.condition _
  have eq := ConcreteCategory.congr_hom
    (congrArg (fun f : powerSheaf i F (j+1) ⟶ cokernel (inclusion i F j) =>
      f.app A.1) hzero) (chart i F (j+1) A ⟨_,hm⟩)
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact eq

theorem projection_chart_res (h : V ≤ U) (x y : layer i F j U)
    (he : quotient i F j U x = quotient i F j U y) :
    (projection i F j).app V.1 (chart i F j V ⟨_,restrict_mem i F j h x.property⟩) =
    (projection i F j).app V.1 (chart i F j V ⟨_,restrict_mem i F j h y.property⟩) :=
  projection_chart i F j V _ _ (quotient_res i F j h x y he)

section
variable {M N : X.Modules} (f : M ⟶ N)

def onOpen (O : X.Opens) : Γ(M,O) →ₗ[Γ(X,O)] Γ(N,O) where
  toFun := f.app O
  map_add' := fun x y => map_add (f.app O).hom x y
  map_smul' := fun r x => f.app_smul r x

theorem onOpen_res {O P : X.Opens} (h : P ≤ O) (x : Γ(M,O)) :
    N.presheaf.map (homOfLE h).op (onOpen f O x) =
      onOpen f P (M.presheaf.map (homOfLE h).op x) :=
  (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE h).op) x).symm

theorem glueOnOpen (O : X.Opens) (x : Γ(M,O)) :
    ∃! y : Γ(N,O), ∀ A : {A : X.affineOpens // A.1 ≤ O},
      N.presheaf.map (homOfLE A.property).op y =
        onOpen f A.val.1 (M.presheaf.map (homOfLE A.property).op x) := by
  let W := fun A : {A : X.affineOpens // A.1 ≤ O} => A.val.1
  have cov : O ≤ ⨆ A, W A := by
    intro p hp
    obtain ⟨A,ha,hpA,hA⟩ := exists_isAffineOpen_mem_and_subset hp
    exact (le_iSup W (⟨⟨A,ha⟩,hA⟩)) hpA
  have restr (A : {A : X.affineOpens // A.1 ≤ O}) :=
    onOpen_res f A.property x
  refine ⟨onOpen f O x, restr, ?_⟩
  intro y hy
  have hc : TopCat.Presheaf.IsCompatible N.presheaf W
      (fun A => N.presheaf.map (homOfLE A.property).op (onOpen f O x)) := by
    intro A B
    change N.presheaf.map _ (N.presheaf.map _ _) =
      N.presheaf.map _ (N.presheaf.map _ _)
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hg := TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩
    W O (fun A => homOfLE A.property) cov _ hc
  exact hg.unique (fun A => (hy A).trans (restr A).symm) (fun A => rfl)

end
end
end Q473.CE74.CartierGlue
