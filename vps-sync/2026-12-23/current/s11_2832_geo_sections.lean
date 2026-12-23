import Mathlib
import Q473Plus.Effect.FixedCanonicalExists
import Q473Plus.Effect.PowerTriv


section

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem fixedCanonical_linePower_quasicoherent
    {X : Scheme.{0}} {K : Type} [Field K] (π : X ⟶ Spec (CommRingCat.of K))
    (D : X.Modules) (h : fixedCanonical π D) (m : ℕ) :
    (linePower D m).IsQuasicoherent := by
  classical
  have line : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.over D U ≅ SheafOfModules.unit _) := h.1
  choose U hx ht using line
  have cov : (Opens.grothendieckTopology X).CoversTop U := by
    rw [Opens.coversTop_iff, IsOpenCover]
    exact eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  let e (x : X) : SheafOfModules.free (R := X.ringCatSheaf.over (U x)) Unit ≅
      SheafOfModules.over (linePower D m) (U x) :=
    (coproductUniqueIso (fun _ : Unit => SheafOfModules.unit
      (X.ringCatSheaf.over (U x)))) ≪≫
        (powerTriv D (U x) (ht x).some m).symm
  let q : SheafOfModules.LocalGeneratorsData.{0} (linePower D m) :=
    { I := X
      X := U
      coversTop := cov
      generators := fun x =>
        (SheafOfModules.free.generatingSections Unit).ofEpi (e x).hom }
  letI : q.IsLocallyFreeData := by
    constructor
    intro x
    dsimp only [q]
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    infer_instance
  exact q.quasiCoherentData.isQuasicoherent

end Q473Plus.Effect.Payload
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
namespace Q473.S11BaseChange
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}}

abbrev incl (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  CommRingCat.ofHom (algebraMap k K)

abbrev scalar {F : Type u} [Field F] (f : X ⟶ Spec (.of F)) (U : X.Opens) :=
  (Scheme.ΓSpecIso (.of F)).inv ≫ f.appLE ⊤ U (by simp)

theorem square (f : X ⟶ Spec (.of k)) (p : Y ⟶ X) (q : Y ⟶ Spec (.of K))
    (H : IsPullback p q f (Spec.map (incl k K))) (U : X.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (p ⁻¹ᵁ U) ∧
    IsPushout (scalar f U) (incl k K) (p.app U) (scalar q (p ⁻¹ᵁ U)) := by
  have hS := isAffineOpen_top (Spec (CommRingCat.of k))
  have hT := isAffineOpen_top (Spec (CommRingCat.of K))
  have ht : ⊤ ≤ (Spec.map (incl k K)) ⁻¹ᵁ ⊤ := by simp
  have hx : U ≤ f ⁻¹ᵁ ⊤ := by simp
  have hy : p ⁻¹ᵁ U = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
  constructor
  · have : IsAffine _ := hU
    have : IsAffine _ := hS
    have : IsAffine _ := hT
    exact .of_isIso (Scheme.Hom.isPullback_resLE H ht hx hy).isoPullback.hom
  · have h := (isIso_pushoutSection_iff H ht hx hy).mp
      (isIso_pushoutSection_of_isAffineOpen H ht hx hy hS hT hU)
    refine h.of_iso (Scheme.ΓSpecIso (.of k)) (Iso.refl _)
      (Scheme.ΓSpecIso (.of K)) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [scalar]
    · have e : (Spec.map (incl k K)).appLE ⊤ ⊤ ht = (Spec.map (incl k K)).appTop :=
        Scheme.Hom.appLE_eq_app (Spec.map (incl k K)) (U := ⊤)
      rw [e]
      exact Scheme.ΓSpecIso_naturality (incl k K)
    · simp [Scheme.Hom.appLE_eq_app]
    · simp [scalar]

set_option backward.isDefEq.respectTransparency false in
theorem algebra_square (f : X ⟶ Spec (.of k)) (p : Y ⟶ X) (q : Y ⟶ Spec (.of K))
    (H : IsPullback p q f (Spec.map (incl k K))) (U : X.Opens) (hU : IsAffineOpen U) :
    letI := (scalar f U).hom.toAlgebra
    letI := (p.app U).hom.toAlgebra
    letI := (scalar q (p ⁻¹ᵁ U)).hom.toAlgebra
    letI := (scalar f U ≫ p.app U).hom.toAlgebra
    letI : IsScalarTower k Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower k K Γ(Y, p ⁻¹ᵁ U) :=
      IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (square f p q H U hU).2.w)
    Algebra.IsPushout k Γ(X, U) K Γ(Y, p ⁻¹ᵁ U) := by
  letI := (scalar f U).hom.toAlgebra
  letI := (p.app U).hom.toAlgebra
  letI := (scalar q (p ⁻¹ᵁ U)).hom.toAlgebra
  letI := (scalar f U ≫ p.app U).hom.toAlgebra
  have h := (square f p q H U hU).2
  letI : IsScalarTower k Γ(X, U) Γ(Y, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k K Γ(Y, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  exact CommRingCat.isPushout_iff_isPushout.mp h

end Q473.S11BaseChange
end

end

section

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

end

section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.ChartScalar
noncomputable section
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] {ι : Type u}
  (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)

def scalars (V : X.Opens) : K →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

abbrev actions (V : X.Opens) : Module K Γ(M,V) :=
  Module.compHom _ (scalars π V)
variable {U : X.Opens} (hU : IsAffineOpen U) (D : X.Modules)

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

set_option backward.isDefEq.respectTransparency false in
theorem chartRing :
    X.presheaf.map (eqToHom (hU.fromSpec.image_top_eq_opensRange.trans
      hU.opensRange_fromSpec)).op ≫ (hU.fromSpec.appIso ⊤).hom =
      (Scheme.ΓSpecIso Γ(X,U)).inv ≫
        (Spec Γ(X,U)).presheaf.map (⊤ : (Spec Γ(X,U)).Opens).leTop.op := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE,
    hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem chart_smul (r : Γ(X,U)) (x : Γ(D,U)) :
    chartSections hU D (r • x) = r • chartSections hU D x := by
  let j := eqToHom (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec)
  change (D.restrictAppIso hU.fromSpec ⊤).inv (D.presheaf.map j.op (r • x)) =
    r • (D.restrictAppIso hU.fromSpec ⊤).inv (D.presheaf.map j.op x)
  rw [D.map_smul, Scheme.Modules.smul_restrictAppIso_inv_apply,
    Scheme.Modules.smul_Spec_def]
  have hr := ConcreteCategory.congr_hom (chartRing hU) r
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hr
  exact congrArg (fun a : Γ(Spec Γ(X,U), ⊤) =>
    a • (D.restrictAppIso hU.fromSpec ⊤).inv (D.presheaf.map j.op x)) hr

theorem chart_scalar (c : K) (x : Γ(D,U)) :
    letI : Module K Γ(D,U) := actions π D U
    letI : Module K Γ(D.restrict hU.fromSpec, ⊤) := Module.compHom _ (scalars π U)
    chartSections hU D (c • x) = c • chartSections hU D x := by
  exact chart_smul hU D (scalars π U c) x

end
end Q473.CE74.ChartScalar
end

section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Q473.CE74.ChartUnit
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (D : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) (hY : IsAffineOpen (p ⁻¹ᵁ U))

abbrev chartMap (p : Y ⟶ X) (U : X.Opens) :=
  Spec.map (p.appLE U (p ⁻¹ᵁ U) le_rfl)

def rightComparison :
    pushforward (chartMap p U) ⋙ pushforward hU.fromSpec ≅
      pushforward hY.fromSpec ⋙ pushforward p :=
  pushforwardComp _ _ ≪≫
    pushforwardCongr (IsAffineOpen.SpecMap_appLE_fromSpec p hU hY le_rfl) ≪≫
    (pushforwardComp _ _).symm

def chartAdj :
    restrictFunctor hU.fromSpec ⋙ pullback (chartMap p U) ⊣
      pushforward hY.fromSpec ⋙ pushforward p :=
  ((restrictAdjunction hU.fromSpec).comp
    (pullbackPushforwardAdjunction (chartMap p U))).ofNatIsoRight
      (rightComparison p hU hY)

def actualAdj :
    pullback p ⋙ restrictFunctor hY.fromSpec ⊣ pushforward hY.fromSpec ⋙ pushforward p :=
  (pullbackPushforwardAdjunction p).comp (restrictAdjunction hY.fromSpec)

def comparison :
    restrictFunctor hU.fromSpec ⋙ pullback (chartMap p U) ≅
      pullback p ⋙ restrictFunctor hY.fromSpec :=
  (chartAdj p hU hY).leftAdjointUniq (actualAdj p hY)

/-- Compare on every open W, including U and any refinement in an overlap. -/
theorem chart_unit (W : X.Opens) (x : Γ(D,W)) :
    ((comparison p hU hY).hom.app D).app (hY.fromSpec ⁻¹ᵁ (p ⁻¹ᵁ W))
      (((rightComparison p hU hY).hom.app
        ((pullback (chartMap p U)).obj (D.restrict hU.fromSpec))).app W
          (((pullbackPushforwardAdjunction (chartMap p U)).unit.app
            (D.restrict hU.fromSpec)).app (hU.fromSpec ⁻¹ᵁ W)
              (((restrictAdjunction hU.fromSpec).unit.app D).app W x))) =
    ((restrictAdjunction hY.fromSpec).unit.app ((pullback p).obj D)).app (p ⁻¹ᵁ W)
      (((pullbackPushforwardAdjunction p).unit.app D).app W x) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (chartAdj p hU hY) (actualAdj p hY) D
  exact ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f W) h) x

def sectionUnit (W : X.Opens) (x : Γ(D,W)) : Γ((pullback p).obj D, p ⁻¹ᵁ W) :=
  ((pullbackPushforwardAdjunction p).unit.app D).app W x

theorem restrict_unit {W T : X.Opens} (i : T ⟶ W) (x : Γ(D,W)) :
    ((pullback p).obj D).presheaf.map ((TopologicalSpace.Opens.map p.base).map i).op
      (sectionUnit p D W x) = sectionUnit p D T (D.presheaf.map i.op x) :=
  (ConcreteCategory.congr_hom
    (((pullbackPushforwardAdjunction p).unit.app D).mapPresheaf.naturality i.op) x).symm

theorem overlap (U V : X.Opens) (x : Γ(D,⊤)) :
    ((pullback p).obj D).presheaf.map
      ((TopologicalSpace.Opens.map p.base).map
        (homOfLE (inf_le_left : U ⊓ V ≤ U))).op
      (sectionUnit p D U (D.presheaf.map U.leTop.op x)) =
    ((pullback p).obj D).presheaf.map
      ((TopologicalSpace.Opens.map p.base).map
        (homOfLE (inf_le_right : U ⊓ V ≤ V))).op
      (sectionUnit p D V (D.presheaf.map V.leTop.op x)) := by
  rw [restrict_unit, restrict_unit]
  simp only [← ConcreteCategory.comp_apply, ← D.presheaf.map_comp]
  rfl

end
end Q473.CE74.ChartUnit
end

section

noncomputable section
open TensorProduct
namespace Q473.Cech2832

variable {k K : Type*} [Field k] [Field K]

def transport {X Y X' Y' : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
    [Module K X] [Module K Y] [Module K X'] [Module K Y']
    (f : X →ₗ[K] Y) (g : X' →ₗ[K] Y')
    (e : X ≃ₗ[K] X') (d : Y ≃ₗ[K] Y')
    (h : ∀ x, g (e x) = d (f x)) : LinearMap.ker f ≃ₗ[K] LinearMap.ker g where
  toFun x := ⟨e x.val, LinearMap.mem_ker.mpr (by
    rw [h, LinearMap.mem_ker.mp x.property, map_zero])⟩
  invFun y := ⟨e.symm y.val, LinearMap.mem_ker.mpr (by
    apply d.injective
    rw [← h, e.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' a x := Subtype.ext (map_smul e a x.val)

variable {ι : Type*} {M : ι → Type*} {N : ι × ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module k (N j)]
    (r : ∀ j : ι × ι, M j.1 →ₗ[k] N j) (s : ∀ j : ι × ι, M j.2 →ₗ[k] N j)

def delta : (∀ i, M i) →ₗ[k] (∀ j, N j) :=
  LinearMap.pi fun j =>
    (r j).comp (LinearMap.proj j.1) - (s j).comp (LinearMap.proj j.2)

variable (K) [Algebra k K]

def deltaK : (∀ i, K ⊗[k] M i) →ₗ[K] (∀ j, K ⊗[k] N j) :=
  LinearMap.pi fun j =>
    (AlgebraTensorModule.lTensor K K (r j)).comp (LinearMap.proj j.1) -
    (AlgebraTensorModule.lTensor K K (s j)).comp (LinearMap.proj j.2)

variable [Fintype ι] [DecidableEq ι]

theorem square (x : K ⊗[k] (∀ i, M i)) :
    deltaK K r s (piRight k K K M x) =
    piRight k K K N (AlgebraTensorModule.lTensor K K (delta r s) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    funext j
    change a ⊗ₜ[k] (r j (x j.1)) - a ⊗ₜ[k] (s j (x j.2)) =
      a ⊗ₜ[k] (r j (x j.1) - s j (x j.2))
    exact (TensorProduct.tmul_sub _ _ _).symm

def comparison :
    (K ⊗[k] LinearMap.ker (delta r s)) ≃ₗ[K] LinearMap.ker (deltaK K r s) :=
  (LinearMap.tensorKerEquiv K K (delta r s)).trans
    (transport _ _ (piRight k K K M) (piRight k K K N) (square K r s))

theorem component (a : K) (x : LinearMap.ker (delta r s)) (i : ι) :
    (comparison K r s (a ⊗ₜ[k] x)).val i = a ⊗ₜ[k] (x.val i) := rfl

end Q473.Cech2832
end

end

section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.BCGlue
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] {ι : Type u}
  (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)

def scalars (V : X.Opens) : K →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

abbrev actions (V : X.Opens) : Module K Γ(M,V) :=
  Module.compHom _ (scalars π V)

theorem scalar_res {W V : X.Opens} (h : W ≤ V) (c : K) :
    X.presheaf.map (homOfLE h).op (scalars π V c) = scalars π W c := by
  let t := π.appTop ((Scheme.ΓSpecIso (.of K)).inv c)
  change X.presheaf.map (homOfLE h).op
    (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op t) =
    X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op t
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl


def res (W V : X.Opens) (h : W ≤ V) :
    letI : ∀ V : X.Opens, Module K Γ(M,V) := actions π M
    Γ(M,V) →ₗ[K] Γ(M,W) := by
  letI : ∀ V : X.Opens, Module K Γ(M,V) := actions π M
  exact
    { toFun := fun s => M.presheaf.map (homOfLE h).op s
      map_add' := fun s t => map_add (M.presheaf.map (homOfLE h).op).hom s t
      map_smul' := by
        intro c s
        change M.presheaf.map (homOfLE h).op (scalars π V c • s) =
          scalars π W c • M.presheaf.map (homOfLE h).op s
        rw [M.map_smul, scalar_res] }

abbrev left (U : ι → X.Opens) (j : ι × ι) :=
  res π M (U j.1 ⊓ U j.2) (U j.1) inf_le_left
abbrev right (U : ι → X.Opens) (j : ι × ι) :=
  res π M (U j.1 ⊓ U j.2) (U j.2) inf_le_right

theorem glue (U : ι → X.Opens) (cover : ⊤ ≤ iSup U) :
    letI : ∀ V : X.Opens, Module K Γ(M,V) := actions π M
    ∃ e : Γ(M,⊤) ≃ₗ[K] LinearMap.ker
      (Q473.Cech2832.delta (M := fun i => Γ(M,U i))
      (N := fun j : ι × ι => Γ(M,U j.1 ⊓ U j.2)) (left π M U) (right π M U)), ∀ s i,
      (e s).val i = M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s := by
  letI : ∀ V : X.Opens, Module K Γ(M,V) := actions π M
  let f : Γ(M,⊤) →ₗ[K] (∀ i, Γ(M,U i)) :=
    LinearMap.pi fun i => res π M (U i) ⊤ le_top
  let d := Q473.Cech2832.delta (M := fun i => Γ(M,U i))
      (N := fun j : ι × ι => Γ(M,U j.1 ⊓ U j.2)) (left π M U) (right π M U)
  have mem (s : ∀ i, Γ(M,U i)) :
      s ∈ LinearMap.ker d ↔ TopCat.Presheaf.IsCompatible M.presheaf U s := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h i j
      exact sub_eq_zero.mp (congrFun h (i,j))
    · intro h
      funext ij
      obtain ⟨i,j⟩ := ij
      exact sub_eq_zero.mpr (h i j)
  have ok (s : Γ(M,⊤)) : f s ∈ LinearMap.ker d := by
    apply (mem _).mpr
    intro i j
    change M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
      (M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
      (M.presheaf.map (homOfLE (le_top : U j ≤ ⊤)).op s)
    simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    rfl
  let g := f.codRestrict (LinearMap.ker d) ok
  have bij : Function.Bijective g := by
    constructor
    · intro s t h
      refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ U ⊤
        (fun i => homOfLE le_top) cover s t ?_
      intro i
      exact congrFun (congrArg Subtype.val h) i
    · intro t
      obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
        U ⊤ (fun i => homOfLE le_top) cover t.val ((mem _).mp t.property)
      exact ⟨s, Subtype.ext (funext fun i => hs i)⟩
  exact ⟨LinearEquiv.ofBijective g bij, fun _ _ => rfl⟩

end
end Q473.CE74.BCGlue
end

namespace Q473.CE74.GeoSections
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Q473.CE74.ChartUnit Q473.CE74.BCGlue Q473.S11BaseChange
open scoped TensorProduct
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{0}} {k K : Type} [Field k] [Field K] [Algebra k K]

theorem chartTop (M : X.Modules) {U : X.Opens} (a : IsAffineOpen U)
    (x : Γ(M,U)) :
    (M.restrict a.fromSpec).presheaf.map (eqToHom a.fromSpec_preimage_self.symm).op
      (((restrictAdjunction a.fromSpec).unit.app M).app U x) =
    ChartScalar.chartSections a M x := by
  change M.presheaf.map ((a.fromSpec.opensFunctor.map
    (eqToHom a.fromSpec_preimage_self.symm)).op)
      (M.presheaf.map (homOfLE (a.fromSpec.image_preimage_le U)).op x) =
    M.presheaf.map (eqToHom (a.fromSpec.image_top_eq_opensRange.trans
      a.opensRange_fromSpec)).op x
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp] <;> rfl

theorem natApp {M N : X.Modules} (g : M ⟶ N) {U V : X.Opens}
    (i : V ⟶ U) (x : Γ(M,U)) :
    N.presheaf.map i.op (g.app U x) = g.app V (M.presheaf.map i.op x) :=
  (ConcreteCategory.congr_hom (g.mapPresheaf.naturality i.op) x).symm

theorem chartFormula (p : Y ⟶ X) (M : X.Modules) {U : X.Opens}
    (a : IsAffineOpen U) (b : IsAffineOpen (p ⁻¹ᵁ U)) (x : Γ(M,U)) :
    ((comparison p a b).hom.app M).app ⊤
      (sectionUnit (chartMap p U) (M.restrict a.fromSpec) ⊤
        (ChartScalar.chartSections a M x)) =
      ChartScalar.chartSections b ((pullback p).obj M) (sectionUnit p M U x) := by
  let N := (pullback (chartMap p U)).obj (M.restrict a.fromSpec)
  let T := ((pullback p).obj M).restrict b.fromSpec
  let i := eqToHom a.fromSpec_preimage_self.symm
  let j := eqToHom b.fromSpec_preimage_self.symm
  let y := ((restrictAdjunction a.fromSpec).unit.app M).app U x
  let z := sectionUnit (chartMap p U) (M.restrict a.fromSpec) (a.fromSpec ⁻¹ᵁ U) y
  have hc := chart_unit p M a b U x
  have hr : N.presheaf.map j.op (((rightComparison p a b).hom.app N).app U z) =
      N.presheaf.map ((TopologicalSpace.Opens.map (chartMap p U).base).map i).op z := by
    let t : (b.fromSpec ⁻¹ᵁ (p ⁻¹ᵁ U)) ⟶
        ((chartMap p U) ⁻¹ᵁ (a.fromSpec ⁻¹ᵁ U)) :=
      eqToHom (congrArg (fun f : Spec Γ(Y,p ⁻¹ᵁ U) ⟶ X => f ⁻¹ᵁ U)
        (IsAffineOpen.SpecMap_appLE_fromSpec p a b le_rfl).symm)
    change N.presheaf.map j.op (N.presheaf.map t.op z) = _
    rw [← ConcreteCategory.comp_apply, ← N.presheaf.map_comp] <;> rfl
  have hh := congrArg (fun s => T.presheaf.map j.op s) hc
  rw [← chartTop M a x, ← restrict_unit, ← chartTop ((pullback p).obj M) b]
  refine Eq.trans ?_ hh
  exact (congrArg (fun s => ((comparison p a b).hom.app M).app ⊤ s) hr.symm).trans
    (natApp ((comparison p a b).hom.app M) j _).symm

def chartLinear (f : X ⟶ Spec (.of k)) (M : X.Modules) {U : X.Opens}
    (a : IsAffineOpen U) :
    letI : Module k Γ(M,U) := actions f M U
    letI : Module k Γ(M.restrict a.fromSpec,⊤) := Module.compHom _ (scalars f U)
    Γ(M,U) ≃ₗ[k] Γ(M.restrict a.fromSpec,⊤) := by
  letI : Module k Γ(M,U) := actions f M U
  letI : Module k Γ(M.restrict a.fromSpec,⊤) := Module.compHom _ (scalars f U)
  exact { ChartScalar.chartSections a M with
    map_smul' := fun c x => ChartScalar.chart_smul a M (scalars f U c) x }

def isoLinear {R : CommRingCat.{0}} (g : k →+* R) {M N : (Spec R).Modules}
    (e : M ≅ N) :
    letI : Module k Γ(M,⊤) := Module.compHom _ g
    letI : Module k Γ(N,⊤) := Module.compHom _ g
    Γ(M,⊤) ≃ₗ[k] Γ(N,⊤) := by
  letI : Module k Γ(M,⊤) := Module.compHom _ g
  letI : Module k Γ(N,⊤) := Module.compHom _ g
  letI := g.toAlgebra
  letI : IsScalarTower k R Γ(M,⊤) := IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower k R Γ(N,⊤) := IsScalarTower.of_compHom _ _ _
  let E : Γ(M,⊤) ≃ₗ[R] Γ(N,⊤) := (moduleSpecΓFunctor.mapIso e).toLinearEquiv
  exact E.restrictScalars k

def topUnit (p : Y ⟶ X) (M : X.Modules) (x : Γ(M,⊤)) :
    Γ((pullback p).obj M,⊤) := sectionUnit p M ⊤ x

variable (f : X ⟶ Spec (.of k)) (p : Y ⟶ X) (q : Y ⟶ Spec (.of K))
    (H : CategoryTheory.IsPullback p q f (Spec.map (incl k K))) (M : X.Modules)

include H in
theorem localComparison [M.IsQuasicoherent] (U : X.Opens) (a : IsAffineOpen U) :
    letI : Module k Γ(M,U) := actions f M U
    letI : Module K Γ((pullback p).obj M,p ⁻¹ᵁ U) := actions q ((pullback p).obj M) _
    ∃ e : K ⊗[k] Γ(M,U) ≃ₗ[K] Γ((pullback p).obj M,p ⁻¹ᵁ U),
      ∀ (c : K) (x : Γ(M,U)), e (c ⊗ₜ[k] x) = c • sectionUnit p M U x := by
  let b := (square f p q H U a).1
  letI := (scalar f U).hom.toAlgebra
  letI := (p.app U).hom.toAlgebra
  letI := (scalar q (p ⁻¹ᵁ U)).hom.toAlgebra
  letI := (scalar f U ≫ p.app U).hom.toAlgebra
  letI : IsScalarTower k Γ(X,U) Γ(Y,p ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k K Γ(Y,p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (square f p q H U a).2.w)
  letI : Algebra.IsPushout k K Γ(X,U) Γ(Y,p ⁻¹ᵁ U) :=
    Algebra.IsPushout.symm (algebra_square f p q H U a)
  let N := M.restrict a.fromSpec
  let φ := p.appLE U (p ⁻¹ᵁ U) le_rfl
  let P := (pullback (Spec.map φ)).obj N
  let T := (pullback p).obj M
  letI : Module k Γ(M,U) := actions f M U
  letI : Module K Γ(T,p ⁻¹ᵁ U) := actions q T _
  letI : Module k Γ(N,⊤) := Module.compHom _ (scalars f U)
  letI : Module K Γ(P,⊤) := Module.compHom _ (scalars q (p ⁻¹ᵁ U))
  letI : Module K Γ(T.restrict b.fromSpec,⊤) := Module.compHom _ (scalars q (p ⁻¹ᵁ U))
  have hφ : φ.hom = algebraMap Γ(X,U) Γ(Y,p ⁻¹ᵁ U) := by
    unfold φ
    rw [Scheme.Hom.appLE_eq_app] <;> rfl
  obtain ⟨e,he⟩ := AffPull.fieldExtension φ N k K hφ
  let i : Γ(P,⊤) ≃ₗ[K] Γ(T.restrict b.fromSpec,⊤) :=
    isoLinear (scalars q (p ⁻¹ᵁ U)) ((comparison p a b).app M)
  let j := chartLinear q T b
  refine ⟨(((chartLinear f M a).baseChange k K _ _).trans e).trans (i.trans j.symm), ?_⟩
  intro c x
  apply j.injective
  change j (j.symm (i (e (c ⊗ₜ[k] ChartScalar.chartSections a M x)))) = j (c • _)
  rw [LinearEquiv.apply_symm_apply, (he c (ChartScalar.chartSections a M x)).1, map_smul j]
  let y : Γ(P,⊤) := sectionUnit (chartMap p U) N ⊤ (ChartScalar.chartSections a M x)
  change i (c • y) = _
  rw [map_smul i]
  exact congrArg (fun z : Γ(T.restrict b.fromSpec,⊤) => c • z) (chartFormula p M a b x)

/-- Compatibility on intersections follows by tensor induction from
naturality of the unit. -/
theorem squareRes {V U : X.Opens} (h : V ≤ U) :
    let T := (pullback p).obj M
    letI : ∀ W : X.Opens, Module k Γ(M,W) := actions f M
    letI : ∀ W : Y.Opens, Module K Γ(T,W) := actions q T
    ∀ (e : K ⊗[k] Γ(M,U) ≃ₗ[K] Γ(T,p ⁻¹ᵁ U))
      (d : K ⊗[k] Γ(M,V) ≃ₗ[K] Γ(T,p ⁻¹ᵁ V)),
    (∀ (c : K) x, e (c ⊗ₜ[k] x) = c • sectionUnit p M U x) →
    (∀ (c : K) x, d (c ⊗ₜ[k] x) = c • sectionUnit p M V x) →
    ∀ x, res q T (p ⁻¹ᵁ V) (p ⁻¹ᵁ U) (p.preimage_mono h) (e x) =
      d (TensorProduct.AlgebraTensorModule.lTensor K K (res f M V U h) x) := by
  let T := (pullback p).obj M
  letI : ∀ W : X.Opens, Module k Γ(M,W) := actions f M
  letI : ∀ W : Y.Opens, Module K Γ(T,W) := actions q T
  intro _ e d he hd x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    change _ = d (c ⊗ₜ[k] (res f M V U h x))
    rw [he, _root_.map_smul (res q T (p ⁻¹ᵁ V) (p ⁻¹ᵁ U) (p.preimage_mono h)), hd]
    exact congrArg (fun z : Γ(T,p ⁻¹ᵁ V) => c • z) (restrict_unit p M (homOfLE h) x)

open Q473.Cech2832 in
include H in
theorem globalComparison [M.IsQuasicoherent] {ι : Type} [Fintype ι]
    (U : ι → X.Opens) (aff : ∀ i, IsAffineOpen (U i))
    (inter : ∀ i j, IsAffineOpen (U i ⊓ U j)) (cover : iSup U = ⊤) :
    let T := (pullback p).obj M
    letI : Module k Γ(M,⊤) := actions f M ⊤
    letI : Module K Γ(T,⊤) := actions q T ⊤
    ∃ E : K ⊗[k] Γ(M,⊤) ≃ₗ[K] Γ(T,⊤),
      ∀ (c : K) (x : Γ(M,⊤)), E (c ⊗ₜ[k] x) = c • topUnit p M x := by
  classical
  let T := (pullback p).obj M
  let V := fun i => p ⁻¹ᵁ U i
  letI : ∀ W : X.Opens, Module k Γ(M,W) := actions f M
  letI : ∀ W : Y.Opens, Module K Γ(T,W) := actions q T
  let A : ι → Type := fun i => Γ(M,U i)
  let B : ι × ι → Type := fun j => Γ(M,U j.1 ⊓ U j.2)
  let C : ι → Type := fun i => Γ(T,V i)
  let D : ι × ι → Type := fun j => Γ(T,V j.1 ⊓ V j.2)
  let r := BCGlue.left f M U
  let s := BCGlue.right f M U
  let t := BCGlue.left q T V
  let u := BCGlue.right q T V
  obtain ⟨g,hg⟩ := glue f M U cover.ge
  obtain ⟨g',hg'⟩ := glue q T V (p.iSup_preimage_eq_top cover).ge
  choose e he using fun i => localComparison f p q H M (U i) (aff i)
  choose d hd using fun j : ι × ι =>
    localComparison f p q H M (U j.1 ⊓ U j.2) (inter j.1 j.2)
  let E : (∀ i, K ⊗[k] A i) ≃ₗ[K] (∀ i, C i) := LinearEquiv.piCongrRight e
  let F : (∀ j, K ⊗[k] B j) ≃ₗ[K] (∀ j, D j) := LinearEquiv.piCongrRight d
  let a := deltaK (M := A) (N := B) K r s
  let b := delta (M := C) (N := D) t u
  have comm : ∀ x, b (E x) = F (a x) := by
    intro x
    funext j
    change t j (e j.1 (x j.1)) - u j (e j.2 (x j.2)) =
      d j (TensorProduct.AlgebraTensorModule.lTensor K K (r j) (x j.1) -
        TensorProduct.AlgebraTensorModule.lTensor K K (s j) (x j.2))
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (squareRes f p q M (inf_le_left : U j.1 ⊓ U j.2 ≤ U j.1)
        (e j.1) (d j) (he j.1) (hd j) (x j.1))
      (squareRes f p q M (inf_le_right : U j.1 ⊓ U j.2 ≤ U j.2)
        (e j.2) (d j) (he j.2) (hd j) (x j.2))
  let h := Q473.Cech2832.transport a b E F comm
  let z := Q473.Cech2832.comparison (M := A) (N := B) K r s
  refine ⟨(((g.baseChange k K _ _).trans z).trans h).trans g'.symm, ?_⟩
  intro c x
  apply g'.injective
  change g' (g'.symm (h (z (c ⊗ₜ[k] g x)))) = g' (c • topUnit p M x)
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  funext i
  change e i (c ⊗ₜ[k] ((g x).val i)) = (g' (c • topUnit p M x)).val i
  rw [hg, he, hg']
  change _ = res q T (V i) ⊤ le_top (c • topUnit p M x)
  rw [_root_.map_smul (res q T (V i) ⊤ le_top)]
  exact congrArg (fun y : Γ(T,V i) => c • y) (restrict_unit p M (U i).leTop x).symm

open Q473Plus.Effect.Payload

include H in
/-- Quasi-compactness supplies a finite cover. Separatedness ensures that
its pairwise intersections are affine. -/
theorem linePowerComparison [IsProper f] (D : X.Modules) (hd : fixedCanonical f D)
    (m : ℕ) :
    let L := linePower D m
    let T := (pullback p).obj L
    letI : Module k Γ(L,⊤) := actions f L ⊤
    letI : Module K Γ(T,⊤) := actions q T ⊤
    ∃ E : K ⊗[k] Γ(L,⊤) ≃ₗ[K] Γ(T,⊤),
      ∀ (c : K) (x : Γ(L,⊤)), E (c ⊗ₜ[k] x) = c • topUnit p L x := by
  classical
  have sep : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from f]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace f
  let C := X.affineCover.finiteSubcover
  have aff (j : C.I₀) : IsAffineOpen (C.f j).opensRange := by
    have : IsAffine (C.X j) := by
      unfold C
      erw [X.affineCover.finiteSubcover_X j]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  letI := fixedCanonical_linePower_quasicoherent f D hd m
  exact globalComparison f p q H (linePower D m) (fun j => (C.f j).opensRange)
    aff (fun i j => (aff i).inf (aff j)) C.iSup_opensRange

/-- The canonical bundle is chosen before the power. The formula on pure
tensors identifies the resulting equivalence with the natural map. -/
theorem geo_sections [IsIntegral X] [CharZero k] [Smooth f] [IsProper f] (K : Type)
    [Field K] [Algebra k K] :
    ∃ D : X.Modules, fixedCanonical f D ∧ ∀ m : ℕ,
      let p := CategoryTheory.Limits.pullback.fst f (Spec.map (incl k K))
      let q := CategoryTheory.Limits.pullback.snd f (Spec.map (incl k K))
      let L := linePower D m
      let T := (pullback p).obj L
      letI : Module k Γ(L,⊤) := actions f L ⊤
      letI : Module K Γ(T,⊤) := actions q T ⊤
      ∃ E : K ⊗[k] Γ(L,⊤) ≃ₗ[K] Γ(T,⊤),
        ∀ (c : K) (x : Γ(L,⊤)), E (c ⊗ₜ[k] x) = c • topUnit p L x := by
  obtain ⟨D,hd⟩ := fixed_canonical_exists f
  exact ⟨D,hd,fun m => linePowerComparison f _ _
    (CategoryTheory.IsPullback.of_hasPullback f (Spec.map (incl k K))) D hd m⟩

end
end Q473.CE74.GeoSections
