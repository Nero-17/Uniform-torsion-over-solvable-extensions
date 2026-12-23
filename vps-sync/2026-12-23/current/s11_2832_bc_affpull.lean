import Mathlib

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Q473.CE74.AffPull
noncomputable section
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

def gammaPush :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))

def pullAdj :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ⊣
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  (tilde.adjunction.comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight (gammaPush φ)

def extAdj :
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor S ⊣
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).comp tilde.adjunction

variable (M : (Spec R).Modules) [M.IsQuasicoherent]

def sectionsIso :
    (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj M) ≅
      moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map φ)).obj M) :=
  tilde.isoTop _ ≪≫ moduleSpecΓFunctor.mapIso
    (((extAdj φ).leftAdjointUniq (pullAdj φ)).app (moduleSpecΓFunctor.obj M) ≪≫
      (Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso M.fromTildeΓ))

open scoped ChangeOfRings in
theorem sectionsIso_one (x : Γ(M, ⊤)) :
    (sectionsIso φ M).hom ((1 : S) ⊗ₜ[R,φ.hom] x) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M).app ⊤ x := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
  let N := moduleSpecΓFunctor.obj M
  let c := ((extAdj φ).leftAdjointUniq (pullAdj φ)).hom.app N
  have h := ConcreteCategory.congr_hom
    (Adjunction.unit_leftAdjointUniq_hom_app (extAdj φ) (pullAdj φ) N) x
  have h₁ : (moduleSpecΓFunctor.map c)
      ((tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj N)).hom ((1 : S) ⊗ₜ[R,φ.hom] x)) =
      (A.unit.app (tilde N)).app ⊤ ((tilde.isoTop N).hom x) := h
  have h₂ := ConcreteCategory.congr_hom
    (tilde.adjunction.right_triangle_components M) x
  have h₃ : M.fromTildeΓ.app ⊤ ((tilde.isoTop N).hom x) = x := h₂
  have nat := A.unit.naturality M.fromTildeΓ
  have hn := ConcreteCategory.congr_hom
    (congrArg (fun f => Scheme.Modules.Hom.app f ⊤) nat) ((tilde.isoTop N).hom x)
  change (A.unit.app M).app ⊤ (M.fromTildeΓ.app ⊤ ((tilde.isoTop N).hom x)) =
    ((Scheme.Modules.pullback (Spec.map φ)).map M.fromTildeΓ).app ⊤
      ((A.unit.app (tilde N)).app ⊤ ((tilde.isoTop N).hom x)) at hn
  rw [h₃] at hn
  exact (congrArg (fun y => ((Scheme.Modules.pullback (Spec.map φ)).map
    M.fromTildeΓ).app ⊤ y) h₁).trans hn.symm

theorem affineTensor [alg : Algebra R S] (ha : alg = φ.hom.toAlgebra) :
    ∃ e : S ⊗[R] Γ(M, ⊤) ≃ₗ[S] Γ((Scheme.Modules.pullback (Spec.map φ)).obj M, ⊤),
      ∀ x : Γ(M, ⊤), e (1 ⊗ₜ[R] x) =
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M).app ⊤ x := by
  subst alg
  exact ⟨(sectionsIso φ M).toLinearEquiv, sectionsIso_one φ M⟩

-- Restriction of the unit on all subopens, in particular every affine refinement.
theorem restrictUnit {X Y : Scheme.{u}} (p : Y ⟶ X) (D : X.Modules)
    {U V : X.Opens} (i : V ⟶ U) (x : Γ(D,U)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app D).app V
        (D.presheaf.map i.op x) =
      ((Scheme.Modules.pullback p).obj D).presheaf.map
        ((TopologicalSpace.Opens.map p.base).map i).op
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app D).app U x) :=
  ConcreteCategory.congr_hom
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app D).mapPresheaf.naturality i.op) x

def unitSection (V : (Spec R).Opens) (x : Γ(M,V)) :
    Γ((Scheme.Modules.pullback (Spec.map φ)).obj M, (Spec.map φ) ⁻¹ᵁ V) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M).app V x

-- R is the ring of the affine chart, S its scalar extension.
theorem fieldExtension (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Algebra k R] [Algebra k S] [Algebra R S] [Algebra K S]
    [IsScalarTower k R S] [IsScalarTower k K S] [Algebra.IsPushout k K R S]
    (hφ : φ.hom = algebraMap R S) :
    letI : Module k Γ(M, ⊤) := Module.compHom _ (algebraMap k R)
    letI : Module K Γ((Scheme.Modules.pullback (Spec.map φ)).obj M, ⊤) :=
      Module.compHom _ (algebraMap K S)
    ∃ e : K ⊗[k] Γ(M, ⊤) ≃ₗ[K] Γ((Scheme.Modules.pullback (Spec.map φ)).obj M, ⊤),
      ∀ (a : K) (x : Γ(M, ⊤)), e (a ⊗ₜ[k] x) =
        algebraMap K S a • unitSection φ M ⊤ x ∧
        ∀ V : (Spec R).Opens,
          ((Scheme.Modules.pullback (Spec.map φ)).obj M).presheaf.map
            ((TopologicalSpace.Opens.map (Spec.map φ).base).map V.leTop).op
            (e (a ⊗ₜ[k] x)) =
          algebraMap K S a • unitSection φ M V (M.presheaf.map V.leTop.op x) := by
  letI : Module k Γ(M, ⊤) := Module.compHom _ (algebraMap k R)
  letI : Module K Γ((Scheme.Modules.pullback (Spec.map φ)).obj M, ⊤) :=
    Module.compHom _ (algebraMap K S)
  letI : IsScalarTower k R Γ(M, ⊤) := IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower K S Γ((Scheme.Modules.pullback (Spec.map φ)).obj M, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  obtain ⟨e, he⟩ := affineTensor φ M (by rw [hφ, toAlgebra_algebraMap])
  refine ⟨(Algebra.IsPushout.cancelBaseChange k K R S Γ(M, ⊤)).symm.trans
    (e.restrictScalars K), ?_⟩
  intro a x
  simp only [LinearEquiv.trans_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul,
    LinearEquiv.restrictScalars_apply]
  have hx : e (algebraMap K S a ⊗ₜ[R] x) =
      algebraMap K S a • unitSection φ M ⊤ x := by
    have h1 : e (1 ⊗ₜ[R] x) = unitSection φ M ⊤ x := he x
    have hmul := e.map_smul (algebraMap K S a) ((1 : S) ⊗ₜ[R] x)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, h1] at hmul
    exact hmul
  refine ⟨hx, ?_⟩
  intro V
  rw [hx, Scheme.Modules.map_smul_Spec]
  exact congrArg (fun z => algebraMap K S a • z)
    (restrictUnit (Spec.map φ) M V.leTop x).symm


variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (D : X.Modules)

/-- Identify sections on the actual open with sections on its canonical spectrum. -/
def chartSections : Γ(D, U) ≃+ Γ(D.restrict hU.fromSpec, ⊤) := by
  let i : Γ(D.restrict hU.fromSpec, ⊤) ≅ Γ(D, U) :=
    D.restrictAppIso hU.fromSpec ⊤ ≪≫
      D.presheaf.mapIso (eqToIso (hU.fromSpec.image_top_eq_opensRange.trans
        hU.opensRange_fromSpec).symm).op
  exact {
    toFun := fun x => i.inv x
    invFun := fun y => i.hom y
    left_inv := fun x => ConcreteCategory.congr_hom i.inv_hom_id x
    right_inv := fun y => ConcreteCategory.congr_hom i.hom_inv_id y
    map_add' := fun x y => map_add i.inv.hom x y }

/-- On the canonical chart of an arbitrary affine open, transport the scalar
action through restriction and compare on all subopens of this chart. -/
theorem affineOpenExtension [D.IsQuasicoherent]
    (ψ : Γ(X, U) ⟶ S) (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Algebra k Γ(X, U)] [Algebra k S] [Algebra Γ(X, U) S] [Algebra K S]
    [IsScalarTower k Γ(X, U) S] [IsScalarTower k K S]
    [Algebra.IsPushout k K Γ(X, U) S] (hψ : ψ.hom = algebraMap Γ(X, U) S) :
    let N := D.restrict hU.fromSpec
    letI : Module k Γ(N, ⊤) := Module.compHom _ (algebraMap k Γ(X, U))
    letI : Module k Γ(D, U) := (chartSections hU D).module k
    letI : Module K Γ((Scheme.Modules.pullback (Spec.map ψ)).obj N, ⊤) :=
      Module.compHom _ (algebraMap K S)
    ∃ e : K ⊗[k] Γ(D, U) ≃ₗ[K] Γ((Scheme.Modules.pullback (Spec.map ψ)).obj N, ⊤),
      ∀ (a : K) (x : Γ(D, U)), e (a ⊗ₜ[k] x) =
        algebraMap K S a • unitSection ψ N ⊤ (chartSections hU D x) ∧
        ∀ V : (Spec Γ(X, U)).Opens,
          ((Scheme.Modules.pullback (Spec.map ψ)).obj N).presheaf.map
            ((TopologicalSpace.Opens.map (Spec.map ψ).base).map V.leTop).op
            (e (a ⊗ₜ[k] x)) =
          algebraMap K S a • unitSection ψ N V
            (N.presheaf.map V.leTop.op (chartSections hU D x)) := by
  let N := D.restrict hU.fromSpec
  letI : Module k Γ(N, ⊤) := Module.compHom _ (algebraMap k Γ(X, U))
  letI : Module k Γ(D, U) := (chartSections hU D).module k
  letI : Module K Γ((Scheme.Modules.pullback (Spec.map ψ)).obj N, ⊤) :=
    Module.compHom _ (algebraMap K S)
  obtain ⟨e, he⟩ := fieldExtension ψ N k K hψ
  refine ⟨(((chartSections hU D).linearEquiv k).baseChange k K _ _).trans e, ?_⟩
  intro a x
  exact he a (chartSections hU D x)


end
end Q473.CE74.AffPull

#print axioms Q473.CE74.AffPull.fieldExtension
#print axioms Q473.CE74.AffPull.restrictUnit
