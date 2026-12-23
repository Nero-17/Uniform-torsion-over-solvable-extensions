import Q473Plus.Effect.RelativeForms
import s11_b2842_common_center
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.RingTheory.Kaehler.Basic

noncomputable section
namespace Q473.DerivGerm2842
open CategoryTheory AlgebraicGeometry Opposite
open Q473Plus.Effect.Payload Q473.CommonCenter2842
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) (x : X)

abbrev forms : PresheafOfModulesOfCommRing.{0} X.presheaf := (relativeForms π).val

abbrev Fiber : Type := ↑(TopCat.Presheaf.stalk (forms π).presheaf x)

def dg (U : X.Opens) (hx : x ∈ U) (a : Γ(X,U)) : Fiber π x :=
  TopCat.Presheaf.germ (forms π).presheaf U x hx ((relativeD π).d (X := op U) a)

theorem dg_res {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) (a : Γ(X,V)) :
    dg π x U hx (X.presheaf.map i.op a) = dg π x V (i.le hx) a := by
  unfold dg
  refine Eq.trans (congrArg
    (fun z => TopCat.Presheaf.germ (forms π).presheaf U x hx z)
    ((relativeD π).d_map i.op a)) ?_
  exact TopCat.Presheaf.germ_res_apply (forms π).presheaf i x hx
    ((relativeD π).d (X := op V) a)

theorem dg_independent {U V : X.Opens} (hu : x ∈ U) (hv : x ∈ V)
    (a : Γ(X,U)) (b : Γ(X,V))
    (h : X.presheaf.germ U x hu a = X.presheaf.germ V x hv b) :
    dg π x U hu a = dg π x V hv b := by
  obtain ⟨W,hw,i,j,e⟩ := X.presheaf.germ_eq x hu hv a b h
  exact (dg_res π x i hw a).symm.trans
    ((congrArg (dg π x W hw) e).trans (dg_res π x j hw b))

theorem exists_value (r : X.presheaf.stalk x) :
    ∃ z : Fiber π x, ∀ (U : X.Opens) (h : x ∈ U) (a : Γ(X,U)),
      X.presheaf.germ U x h a = r → z = dg π x U h a := by
  obtain ⟨U,h,a,rfl⟩ := X.presheaf.exists_germ_eq r
  exact ⟨dg π x U h a, fun _ h' b e => dg_independent π x h h' a b e.symm⟩

def value (r : X.presheaf.stalk x) : Fiber π x := (exists_value π x r).choose

theorem value_germ (U : X.Opens) (h : x ∈ U) (a : Γ(X,U)) :
    value π x (X.presheaf.germ U x h a) = dg π x U h a :=
  (exists_value π x _).choose_spec U h a rfl

theorem same_open (r s : X.presheaf.stalk x) :
    ∃ (U : X.Opens) (h : x ∈ U) (a b : Γ(X,U)),
      X.presheaf.germ U x h a = r ∧ X.presheaf.germ U x h b = s := by
  obtain ⟨V,hv,a,rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨U,i,h,b,hb⟩ := X.presheaf.exists_le_germ_eq s hv
  exact ⟨U,h,X.presheaf.map (homOfLE i).op a,b,
    X.presheaf.germ_res_apply (homOfLE i) x h a,hb⟩

theorem value_add (r s : X.presheaf.stalk x) :
    value π x (r+s) = value π x r + value π x s := by
  obtain ⟨U,h,a,b,rfl,rfl⟩ := same_open x r s
  have hadd : X.presheaf.germ U x h (a + b) =
      X.presheaf.germ U x h a + X.presheaf.germ U x h b :=
    (X.presheaf.germ U x h).hom.map_add a b
  rw [← hadd, value_germ, value_germ, value_germ]
  unfold dg
  rw [map_add]
  exact (TopCat.Presheaf.germ (forms π).presheaf U x h).hom.map_add _ _

theorem value_mul (r s : X.presheaf.stalk x) :
    value π x (r*s) = r • value π x s + s • value π x r := by
  obtain ⟨U,h,a,b,rfl,rfl⟩ := same_open x r s
  have hmul : X.presheaf.germ U x h (a * b) =
      X.presheaf.germ U x h a * X.presheaf.germ U x h b :=
    (X.presheaf.germ U x h).hom.map_mul a b
  rw [← hmul, value_germ, value_germ, value_germ]
  unfold dg
  rw [(relativeD π).d_mul]
  refine ((TopCat.Presheaf.germ (forms π).presheaf U x h).hom.map_add _ _).trans ?_
  exact congrArg₂ (· + ·)
    ((forms π).germ_smul x U h a ((relativeD π).d (X := op U) b))
    ((forms π).germ_smul x U h b ((relativeD π).d (X := op U) a))

theorem value_const (c : k) :
    letI := stalkAlg π x
    value π x (algebraMap k (X.presheaf.stalk x) c) = 0 := by
  letI := stalkAlg π x
  change value π x (X.presheaf.germ ⊤ x trivial (Q473.B2842A.baseRing π ⊤ c)) = 0
  rw [value_germ]
  have e : (relativeD π).d (X := op ⊤) (Q473.B2842A.baseRing π ⊤ c) = 0 :=
    (toConstant π (relativeD π)).d_app (X := op ⊤) c
  unfold dg
  rw [e]
  exact (TopCat.Presheaf.germ (forms π).presheaf ⊤ x trivial).hom.map_zero

abbrev scalars : Module k (Fiber π x) :=
  letI := stalkAlg π x
  Module.compHom _ (algebraMap k (X.presheaf.stalk x))

def deriv :
    letI := stalkAlg π x
    letI := scalars π x
    Derivation k (X.presheaf.stalk x) (Fiber π x) := by
  letI := stalkAlg π x
  letI := scalars π x
  refine Derivation.mk' { toFun := value π x, map_add' := value_add π x, map_smul' := ?_ } (value_mul π x)
  intro c r
  change value π x (c • r) = algebraMap k (X.presheaf.stalk x) c • value π x r
  rw [Algebra.smul_def, value_mul, value_const π x c, smul_zero, add_zero]

def compare :
    letI := stalkAlg π x
    KaehlerDifferential k (X.presheaf.stalk x) →ₗ[X.presheaf.stalk x] Fiber π x := by
  letI := stalkAlg π x
  letI := scalars π x
  letI : IsScalarTower k (X.presheaf.stalk x) (Fiber π x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (deriv π x).liftKaehlerDifferential

theorem compare_D (U : X.Opens) (h : x ∈ U) (a : Γ(X,U)) :
    letI := stalkAlg π x
    compare π x (KaehlerDifferential.D k _ (X.presheaf.germ U x h a)) =
      dg π x U h a := by
  letI := stalkAlg π x
  letI := scalars π x
  letI : IsScalarTower k (X.presheaf.stalk x) (Fiber π x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ((deriv π x).liftKaehlerDifferential_comp_D
    (X.presheaf.germ U x h a)).trans (value_germ π x U h a)

theorem compare_generic (U : X.Opens) (h : x ∈ U) (a : Γ(X,U)) :
    letI := stalkAlg π x
    letI := stalkAlg π (genericPoint X)
    let η := genericPoint_specializes x
    TopCat.Presheaf.stalkSpecializes (forms π).presheaf η
      (compare π x (KaehlerDifferential.D k _ (X.presheaf.germ U x h a))) =
    compare π (genericPoint X) (KaehlerDifferential.D k _
      (X.presheaf.germ U (genericPoint X) (η.mem_open U.isOpen h) a)) := by
  letI := stalkAlg π x
  letI := stalkAlg π (genericPoint X)
  dsimp only
  rw [compare_D, compare_D]
  unfold dg
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

#print axioms forms
#print axioms Fiber
#print axioms dg
#print axioms dg_res
#print axioms dg_independent
#print axioms exists_value
#print axioms value
#print axioms value_germ
#print axioms same_open
#print axioms value_add
#print axioms value_mul
#print axioms value_const
#print axioms scalars
#print axioms deriv
#print axioms compare
#print axioms compare_D
#print axioms compare_generic

end Q473.DerivGerm2842
end
