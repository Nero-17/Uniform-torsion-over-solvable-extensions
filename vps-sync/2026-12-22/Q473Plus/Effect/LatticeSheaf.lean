import Q473Plus.Effect.StalkSpan
import Q473Plus.Effect.TransitionLine
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Opposite Payload
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {V : Type} [AddCommGroup V] [Module X.functionField V]
structure Lattices (X : Scheme.{0}) [IsIntegral X] (V : Type) [AddCommGroup V] [Module X.functionField V] where
  atPoint : X → AddSubgroup V
  stable : ∀ (U : X.Opens) (h : genericPoint X ∈ U) (r : Γ(X,U)) (x : X), x ∈ U →
    ∀ v ∈ atPoint x, (X.presheaf.germ U _ h r : X.functionField) • v ∈ atPoint x

namespace Lattices
variable (L : Lattices X V)
def value (U : X.Opens) : AddSubgroup (PLift (genericPoint X ∈ U) → V) where
  carrier := {f | ∀ h x, x ∈ U → f h ∈ L.atPoint x}
  zero_mem' := fun _ x _ => (L.atPoint x).zero_mem
  add_mem' := fun h k i x hx => (L.atPoint x).add_mem (h i x hx) (k i x hx)
  neg_mem' := fun h i x hx => (L.atPoint x).neg_mem (h i x hx)
instance action (U : X.Opens) : Module Γ(X,U) (L.value U) where
  smul r s := ⟨fun h => (X.presheaf.germ U _ h.down r : X.functionField) • s.val h,
    fun h x hx => L.stable U h.down r x hx _ (s.property h x hx)⟩
  one_smul s := by apply Subtype.ext; funext h; exact (congrArg (· • s.val h) (map_one (X.presheaf.germ U _ h.down).hom)).trans (one_smul _ _)
  mul_smul r t s := by apply Subtype.ext; funext h; exact (congrArg (· • s.val h) (map_mul (X.presheaf.germ U _ h.down).hom r t)).trans (mul_smul _ _ _)
  smul_zero r := by apply Subtype.ext; funext h; exact smul_zero (X.presheaf.germ U _ h.down r : X.functionField)
  smul_add r s t := by apply Subtype.ext; funext h; exact smul_add (X.presheaf.germ U _ h.down r : X.functionField) (s.val h) (t.val h)
  add_smul r t s := by apply Subtype.ext; funext h; exact (congrArg (· • s.val h) (map_add (X.presheaf.germ U _ h.down).hom r t)).trans (add_smul _ _ _)
  zero_smul s := by apply Subtype.ext; funext h; exact (congrArg (· • s.val h) (map_zero (X.presheaf.germ U _ h.down).hom)).trans (zero_smul _ _)

def res {U W : X.Opens} (g : W ⟶ U) :
    L.value U →ₛₗ[(X.presheaf.map g.op).hom] L.value W where
  toFun s := ⟨fun h => s.val ⟨g.le h.down⟩,fun h x hx => s.property ⟨g.le h.down⟩ x (g.le hx)⟩
  map_add' _ _ := rfl
  map_smul' r s := by
    apply Subtype.ext
    funext h
    have eq := ConcreteCategory.congr_hom (X.presheaf.germ_res g _ h.down) r
    exact congrArg (fun a : X.functionField => a • s.val ⟨g.le h.down⟩) eq.symm

def raw : PresheafOfModulesOfCommRing X.presheaf where
  obj U := ModuleCat.of Γ(X,U.unop) (L.value U.unop)
  map g := ModuleCat.semilinearMapAddEquiv _ _ _ (L.res g.unop)
  map_id U := by ext s; rfl
  map_comp f g := by ext s; rfl
def bundle : X.Modules where
  val := L.raw
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing L.raw.presheaf).mpr
    intro ι U s hs
    let a : ∀ i, L.value (U i) := s
    have agree (i j : ι) (hi : genericPoint X ∈ U i) (hj : genericPoint X ∈ U j) :
        (a i).val ⟨hi⟩ = (a j).val ⟨hj⟩ := by
      exact congrArg (fun v : L.value (U i ⊓ U j) => v.val ⟨hi,hj⟩) (hs i j)
    let k := fun h : PLift (genericPoint X ∈ iSup U) => (TopologicalSpace.Opens.mem_iSup.mp h.down).choose
    have hk (h : PLift (genericPoint X ∈ iSup U)) : genericPoint X ∈ U (k h) :=
      (TopologicalSpace.Opens.mem_iSup.mp h.down).choose_spec
    let z : L.value (iSup U) := ⟨fun h => (a (k h)).val ⟨hk h⟩, by
      intro h x hx
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      have hg : genericPoint X ∈ U i :=
        ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr ⟨x,trivial,hi⟩
      dsimp only
      rw [agree (k h) i (hk h) hg]
      exact (a i).property ⟨hg⟩ x hi⟩
    refine ⟨z,?_,?_⟩
    · intro i
      apply Subtype.ext
      funext h
      exact agree _ i (hk ⟨le_iSup U i h.down⟩) h.down
    · intro w hw
      apply Subtype.ext
      funext h
      exact congrArg (fun v : L.value (U (k h)) => v.val ⟨hk h⟩) (hw (k h))
#print axioms bundle
end Lattices
end
end Q473Plus.Effect.Degree
