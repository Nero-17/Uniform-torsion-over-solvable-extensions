import Q473Plus.Effect.Transitions
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} (a : Transitions U)
namespace Transitions
abbrev Ind (U : J → X.Opens) (V : X.Opens) := {i : J // V ≤ U i}

def entry {V : X.Opens} (i j : Ind U V) : Γ(X,V) :=
  X.presheaf.map (homOfLE (le_inf i.2 j.2)).op (a.val i.1 j.1)

theorem entry_mul {V : X.Opens} (i j k : Ind U V) :
    a.entry i j * a.entry j k = a.entry i k := a.mul V _ _ _ i.2 j.2 k.2

theorem entry_one {V : X.Opens} (i : Ind U V) : a.entry i i = 1 := by
  have h := congrArg (X.presheaf.map (homOfLE i.2).op) (a.one i.1)
  rw [map_one,← ConcreteCategory.comp_apply,← Functor.map_comp] at h
  exact h

def compatible (V : X.Opens) : Submodule Γ(X,V) (Ind U V → Γ(X,V)) where
  carrier := {s | ∀ i j, s i * a.entry i j = s j}
  add_mem' := by
    intro s t hs ht i j
    simp only [Pi.add_apply,add_mul,hs i j,ht i j]
  zero_mem' := by intro i j; simp
  smul_mem' := by
    intro r s hs i j
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,hs i j]

def coordIso (V : X.Opens) (i : Ind U V) : a.compatible V ≃ₗ[Γ(X,V)] Γ(X,V) where
  toFun s := s.1 i
  invFun r := ⟨fun k => r * a.entry i k,fun j k => by rw [mul_assoc,entry_mul]⟩
  left_inv s := Subtype.ext (funext fun j => s.2 i j)
  right_inv r := by simp [entry_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def down {V W : X.Opens} (g : W ≤ V) (i : Ind U V) : Ind U W := ⟨i.1,g.trans i.2⟩

theorem entry_res {V W : X.Opens} (g : W ≤ V) (i j : Ind U V) :
    X.presheaf.map (homOfLE g).op (a.entry i j) = a.entry (down g i) (down g j) := by
  unfold entry
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl
end Transitions
end
end Q473Plus.Effect.Payload
