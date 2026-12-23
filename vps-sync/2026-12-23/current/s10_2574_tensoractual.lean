import Mathlib
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
noncomputable section
namespace Q473.CE74.TensorActual2574
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {E : Scheme.{u}}

/-- The actual presheaf tensor in the second variable fixed at A. -/
abbrev right (A : E.Modules) :=
  tensorRight (C := PresheafOfModulesOfCommRing.{u} E.presheaf) A.val

abbrev sheafify (E : Scheme.{u}) :=
  PresheafOfModules.sheafification.{u} (R := E.ringCatSheaf) (𝟙 E.ringCatSheaf.obj)

def twist (A : E.Modules) : E.Modules ⥤ E.Modules :=
  toPresheafOfModules E ⋙ right A ⋙ sheafify E

theorem twist_obj (A M : E.Modules) :
    (twist A).obj M = (sheafify E).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := E.presheaf) M.val A.val) := rfl

theorem twist_map (A : E.Modules) {M N : E.Modules} (f : M ⟶ N) :
    (twist A).map f = (sheafify E).map
      (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := E.presheaf) f.val (𝟙 A.val)) := rfl

theorem twist_id (A M : E.Modules) :
    (twist A).map (𝟙 M) = 𝟙 ((twist A).obj M) := (twist A).map_id M

theorem twist_comp (A : E.Modules) {M N P : E.Modules} (f : M ⟶ N) (g : N ⟶ P) :
    (twist A).map (f ≫ g) = (twist A).map f ≫ (twist A).map g := (twist A).map_comp f g

instance twistAdditive (A : E.Modules) : (twist A).Additive := by
  letI : (toPresheafOfModules E).Additive := ⟨by intros; rfl⟩
  letI : (sheafify E).IsLeftAdjoint :=
    (PresheafOfModules.sheafificationAdjunction.{u} (R := E.ringCatSheaf)
      (𝟙 E.ringCatSheaf.obj)).isLeftAdjoint
  letI : (sheafify E).Additive := Functor.additive_of_preservesBinaryBiproducts _
  letI : (right A).Additive := Functor.additive_of_preservesBinaryBiproducts _
  unfold twist
  infer_instance

def power (T : E.Modules ⥤ E.Modules) : ℕ → E.Modules ⥤ E.Modules
  | 0 => 𝟭 _
  | n+1 => power T n ⋙ T

theorem power_zero (A : E.Modules) : power (twist A) 0 = 𝟭 _ := rfl

theorem power_succ (A : E.Modules) (n : ℕ) :
    power (twist A) (n+1) = power (twist A) n ⋙ twist A := rfl

instance powerAdditive (T : E.Modules ⥤ E.Modules) [T.Additive] (n : ℕ) :
    (power T n).Additive := by
  induction n with
  | zero => change (𝟭 E.Modules).Additive; infer_instance
  | succ n ih =>
    change (power T n ⋙ T).Additive
    letI := ih
    infer_instance

theorem twist_add (A : E.Modules) {M N : E.Modules} (f g : M ⟶ N) :
    (twist A).map (f + g) = (twist A).map f + (twist A).map g := (twist A).map_add

theorem twist_zero (A M N : E.Modules) :
    (twist A).map (0 : M ⟶ N) = 0 := (twist A).map_zero _ _

theorem power_add (A : E.Modules) (n : ℕ) {M N : E.Modules} (f g : M ⟶ N) :
    (power (twist A) n).map (f + g) =
      (power (twist A) n).map f + (power (twist A) n).map g :=
  (power (twist A) n).map_add

theorem power_map_zero (A M N : E.Modules) (n : ℕ) :
    (power (twist A) n).map (0 : M ⟶ N) = 0 := (power (twist A) n).map_zero _ _

#print axioms twistAdditive
#print axioms twist_add
#print axioms power_add
#print axioms power_map_zero
end Q473.CE74.TensorActual2574