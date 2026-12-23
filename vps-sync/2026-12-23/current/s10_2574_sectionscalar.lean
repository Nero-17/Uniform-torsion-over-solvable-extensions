import Mathlib

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.SectionScalar2574
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Scheme.{u}} {K : Type u} [Field K]
    (p : E ⟶ Spec (CommRingCat.of K))

def scalar : K →+* Γ(E, ⊤) :=
  p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

def sectionModule (M : E.Modules) : Module K Γ(M, ⊤) :=
  Module.compHom _ (scalar p)

theorem section_smul (M : E.Modules) (a : K) (x : Γ(M, ⊤)) :
    letI : Module K Γ(M, ⊤) := sectionModule p M
    a • x = scalar p a • x := rfl

variable {M N P : E.Modules}

def linear (f : M ⟶ N) :
    letI : Module K Γ(M, ⊤) := sectionModule p M
    letI : Module K Γ(N, ⊤) := sectionModule p N
    Γ(M, ⊤) →ₗ[K] Γ(N, ⊤) := by
  letI : Module K Γ(M, ⊤) := sectionModule p M
  letI : Module K Γ(N, ⊤) := sectionModule p N
  exact { toFun := f.app ⊤
          map_add' := fun x y => map_add (f.app ⊤).hom x y
          map_smul' := fun a x => Scheme.Modules.Hom.app_smul f (scalar p a) x }

@[simp] theorem linear_apply (f : M ⟶ N) (x : Γ(M, ⊤)) :
    linear p f x = f.app ⊤ x := rfl

theorem linear_id (M : E.Modules) :
    letI : Module K Γ(M, ⊤) := sectionModule p M
    linear p (𝟙 M) = LinearMap.id := by
  letI : Module K Γ(M, ⊤) := sectionModule p M
  apply LinearMap.ext
  intro x
  rfl

theorem linear_comp (f : M ⟶ N) (g : N ⟶ P) :
    letI : Module K Γ(M, ⊤) := sectionModule p M
    letI : Module K Γ(N, ⊤) := sectionModule p N
    letI : Module K Γ(P, ⊤) := sectionModule p P
    linear p (f ≫ g) = (linear p g).comp (linear p f) := by
  letI : Module K Γ(M, ⊤) := sectionModule p M
  letI : Module K Γ(N, ⊤) := sectionModule p N
  letI : Module K Γ(P, ⊤) := sectionModule p P
  apply LinearMap.ext
  intro x
  rfl

theorem linear_add (f g : M ⟶ N) :
    letI : Module K Γ(M, ⊤) := sectionModule p M
    letI : Module K Γ(N, ⊤) := sectionModule p N
    linear p (f + g) = linear p f + linear p g := by
  letI : Module K Γ(M, ⊤) := sectionModule p M
  letI : Module K Γ(N, ⊤) := sectionModule p N
  apply LinearMap.ext
  intro x
  rfl

theorem linear_zero (M N : E.Modules) :
    letI : Module K Γ(M, ⊤) := sectionModule p M
    letI : Module K Γ(N, ⊤) := sectionModule p N
    linear p (0 : M ⟶ N) = 0 := by
  letI : Module K Γ(M, ⊤) := sectionModule p M
  letI : Module K Γ(N, ⊤) := sectionModule p N
  apply LinearMap.ext
  intro x
  rfl

def equiv (e : M ≅ N) :
    letI : Module K Γ(M, ⊤) := sectionModule p M
    letI : Module K Γ(N, ⊤) := sectionModule p N
    Γ(M, ⊤) ≃ₗ[K] Γ(N, ⊤) := by
  letI : Module K Γ(M, ⊤) := sectionModule p M
  letI : Module K Γ(N, ⊤) := sectionModule p N
  exact { toFun := linear p e.hom
          map_add' := fun x y => (linear p e.hom).map_add x y
          map_smul' := fun a x => (linear p e.hom).map_smul a x
          invFun := linear p e.inv
          left_inv := fun x => by
            exact congrArg (fun h : M ⟶ M => h.app ⊤ x) e.hom_inv_id
          right_inv := fun y => by
            exact congrArg (fun h : N ⟶ N => h.app ⊤ y) e.inv_hom_id }

@[simp] theorem equiv_apply (e : M ≅ N) (x : Γ(M, ⊤)) :
    equiv p e x = e.hom.app ⊤ x := rfl

@[simp] theorem equiv_symm_apply (e : M ≅ N) (y : Γ(N, ⊤)) :
    (equiv p e).symm y = e.inv.app ⊤ y := rfl

variable (T : ℕ → E.Modules ⥤ E.Modules)

def twistModule (M : E.Modules) (m : ℕ) : Module K Γ((T m).obj M, ⊤) :=
  sectionModule p ((T m).obj M)

def twistLinear (f : M ⟶ N) (m : ℕ) :
    letI : Module K Γ((T m).obj M, ⊤) := twistModule p T M m
    letI : Module K Γ((T m).obj N, ⊤) := twistModule p T N m
    Γ((T m).obj M, ⊤) →ₗ[K] Γ((T m).obj N, ⊤) :=
  linear p ((T m).map f)

theorem twistLinear_apply (f : M ⟶ N) (m : ℕ) (x : Γ((T m).obj M, ⊤)) :
    twistLinear p T f m x = ((T m).map f).app ⊤ x := rfl

theorem twist_smul (M : E.Modules) (m : ℕ) (a : K) (x : Γ((T m).obj M, ⊤)) :
    letI : Module K Γ((T m).obj M, ⊤) := twistModule p T M m
    a • x = scalar p a • x := rfl

theorem twist_equiv (e : M ≅ N) (m : ℕ) :
    (∀ x : Γ((T m).obj M, ⊤), equiv p ((T m).mapIso e) x = ((T m).map e.hom).app ⊤ x) ∧
    (∀ y : Γ((T m).obj N, ⊤), (equiv p ((T m).mapIso e)).symm y = ((T m).map e.inv).app ⊤ y) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end
end Q473.CE74.SectionScalar2574
#print axioms Q473.CE74.SectionScalar2574.linear
#print axioms Q473.CE74.SectionScalar2574.equiv
#print axioms Q473.CE74.SectionScalar2574.twistLinear
