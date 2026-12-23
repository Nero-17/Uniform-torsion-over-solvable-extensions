import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

namespace Q473.CE74.AffineQuotientChart
noncomputable section
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section Affine
variable {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (a : M ⟶ N)

abbrev quo : ModuleCat R := ModuleCat.of R (N ⧸ LinearMap.range a.hom)
abbrev π : N ⟶ quo a := ModuleCat.ofHom (LinearMap.range a.hom).mkQ

def sheafIso : tilde (quo a) ≅ cokernel ((tilde.functor R).map a) :=
  (CokernelCofork.mapIsColimit _ (ModuleCat.cokernelIsColimit a)
    (tilde.functor R)).coconePointUniqueUpToIso (colimit.isColimit _)

theorem sheafIso_π :
    (tilde.functor R).map (π a) ≫ (sheafIso a).hom =
      cokernel.π ((tilde.functor R).map a) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (CokernelCofork.mapIsColimit _ (ModuleCat.cokernelIsColimit a)
      (tilde.functor R)) (colimit.isColimit _) WalkingParallelPair.one

abbrev sections := moduleSpecΓFunctor.obj (cokernel ((tilde.functor R).map a))

def compare : quo a ≅ sections a :=
  (tilde.toTildeΓNatIso (R := R)).app (quo a) ≪≫ moduleSpecΓFunctor.mapIso (sheafIso a)

def project : N ⟶ sections a :=
  (tilde.toTildeΓNatIso (R := R)).hom.app N ≫
    moduleSpecΓFunctor.map (cokernel.π ((tilde.functor R).map a))

theorem representative : π a ≫ (compare a).hom = project a := by
  change π a ≫ (tilde.toTildeΓNatIso (R := R)).hom.app (quo a) ≫
      moduleSpecΓFunctor.map (sheafIso a).hom = _
  rw [← Category.assoc]
  have h : π a ≫ (tilde.toTildeΓNatIso (R := R)).hom.app (quo a) =
      (tilde.toTildeΓNatIso (R := R)).hom.app N ≫
        moduleSpecΓFunctor.map ((tilde.functor R).map (π a)) :=
    (tilde.toTildeΓNatIso (R := R)).hom.naturality (π a)
  rw [h, Category.assoc, ← Functor.map_comp, sheafIso_π]
  rfl

theorem criterion (x y : N) :
    project a x = project a y ↔ x - y ∈ LinearMap.range a.hom := by
  rw [← representative]
  change (compare a).hom (π a x) = (compare a).hom (π a y) ↔ _
  rw [(ConcreteCategory.bijective_of_isIso (compare a).hom).injective.eq_iff]
  exact Submodule.Quotient.eq _

theorem onto : Function.Surjective (project a) := by
  rw [← representative]
  exact (ConcreteCategory.bijective_of_isIso (compare a).hom).surjective.comp
    (Submodule.mkQ_surjective _)

end Affine

variable {X B : Scheme.{u}} (i : B ⟶ X) (F : X.Modules) (j : ℕ)
    {U V : X.affineOpens}

abbrev layer (U : X.affineOpens) : Submodule Γ(X,U) Γ(F,U) :=
  (i.ker.ideal U) ^ j • (⊤ : Submodule Γ(X,U) Γ(F,U))

def adjacent (U : X.affineOpens) :
    ModuleCat.of Γ(X,U) (layer i F (j+1) U) ⟶ ModuleCat.of Γ(X,U) (layer i F j U) :=
  ModuleCat.ofHom (Submodule.inclusion (show layer i F (j+1) U ≤ layer i F j U from
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ j))))

abbrev chartIso (U : X.affineOpens) := compare (adjacent i F j U)

theorem restrict_mem (h : V ≤ U) (x : Γ(F,U)) (hx : x ∈ layer i F j U) :
    F.presheaf.map (homOfLE h).op x ∈ layer i F j V := by
  refine Submodule.smul_induction_on
    (p := fun z : Γ(F,U.1) => F.presheaf.map (homOfLE h).op z ∈ layer i F j V) hx ?_ ?_
  · intro r hr z _
    let a : V.1 ⟶ U.1 := homOfLE h
    have e := Ideal.mem_map_of_mem (X.presheaf.map a.op).hom hr
    rw [Ideal.map_pow, show Ideal.map (X.presheaf.map a.op).hom (i.ker.ideal U) =
      i.ker.ideal V from i.ker.map_ideal h] at e
    change F.presheaf.map a.op (r • z) ∈ layer i F j V
    erw [F.map_smul]
    exact Submodule.smul_mem_smul e
      (show F.presheaf.map a.op z ∈ (⊤ : Submodule Γ(X,V.1) Γ(F,V.1)) from trivial)
  · intro x y hx hy
    rw [map_add]
    exact (layer i F j V).add_mem hx hy

def res (h : V ≤ U) (x : layer i F j U) : layer i F j V :=
  ⟨_, restrict_mem i F j h x x.property⟩

theorem eq_iff (x y : layer i F j U) :
    project (adjacent i F j U) x = project (adjacent i F j U) y ↔
      x.val - y.val ∈ layer i F (j+1) U := by
  rw [criterion]
  constructor
  · rintro ⟨z, hz⟩
    have he : z.val = x.val - y.val := congrArg Subtype.val hz
    exact he ▸ z.property
  · intro h
    exact ⟨⟨_, h⟩, Subtype.ext rfl⟩

def sectionRes (h : V ≤ U) (s : sections (adjacent i F j U)) :
    sections (adjacent i F j V) :=
  project (adjacent i F j V) (res i F j h ((onto (adjacent i F j U) s).choose))

theorem restriction_square (h : V ≤ U) (x : layer i F j U) :
    sectionRes i F j h (project (adjacent i F j U) x) =
      project (adjacent i F j V) (res i F j h x) := by
  unfold sectionRes
  apply (eq_iff i F j _ _).mpr
  have he := (onto (adjacent i F j U) (project (adjacent i F j U) x)).choose_spec
  have hm := (eq_iff i F j _ _).mp he
  have hy := restrict_mem i F (j+1) h _ hm
  rw [map_sub] at hy
  exact hy

end
end Q473.CE74.AffineQuotientChart
