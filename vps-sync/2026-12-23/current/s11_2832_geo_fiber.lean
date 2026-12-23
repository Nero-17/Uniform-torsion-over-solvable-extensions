import Mathlib
import Q473Plus.Effect.NormalizedFrames
import Q473Plus.Effect.GenericCancel
import Q473Plus.Effect.SectionField
import Q473Plus.Effect.FixedCanonicalExists
import Q473Plus.Effect.AffineDimension
import Q473Plus.Effect.PowerTriv
import Q473Plus.Effect.GenericPowerFrame

-- Signed proofs from s11_2832_aux_germmono.lean and s11_2832_aux_formrank.lean.
namespace GeoFiber2832

namespace Q473.GermMono2832
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

variable {X : Scheme.{0}} [IsIntegral X] (M : X.Modules)

private theorem coefficient (V U W : X.Opens) (i : W ≤ V) (j : W ≤ U)
    (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
    (p : genericPoint X ∈ W) (s : Γ(M,V)) (a : Γ(X,W))
    (ha : a • M.presheaf.map (homOfLE j).op (frameOfIso M U f) =
      M.presheaf.map (homOfLE i).op s) :
    (X.presheaf.germ W _ p a : X.functionField) •
      M.presheaf.germ U _ (j p) (frameOfIso M U f) =
      M.presheaf.germ V _ (i p) s := by
  have hi := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE i) _ p) s
  have hj := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE j) _ p) (frameOfIso M U f)
  rw [ConcreteCategory.comp_apply, ← ha] at hi
  rw [ConcreteCategory.comp_apply] at hj
  rw [← hj]
  exact ((underlyingModule M).germ_smul _ W p a
    (M.presheaf.map (homOfLE j).op (frameOfIso M U f))).symm.trans hi

/-- The open-set form supplies the entire hz argument of big_image_of_cover. -/
theorem germ_injective (line : isLineModule M) (V : X.Opens)
    (hv : genericPoint X ∈ V) :
    Function.Injective (M.presheaf.germ V (genericPoint X) hv) := by
  intro s t eq
  choose U hu e using line
  let W : V → X.Opens := fun x => V ⊓ U x.val
  have cov : V ≤ iSup W := fun x hx =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hx,hu x⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,M.isSheaf⟩ W V
    (fun _ => homOfLE inf_le_left) cov
  intro x
  let i : W x ≤ V := inf_le_left
  let j : W x ≤ U x.val := inf_le_right
  let f := (e x.val).some
  have hne : Nonempty (W x) := ⟨⟨x.val,x.property,hu x.val⟩⟩
  have p : genericPoint X ∈ W x :=
    ((genericPoint_spec X).mem_open_set_iff (W x).isOpen).mpr (by simpa using hne)
  obtain ⟨a,ha⟩ := iso_local_frame M _ f _ j (M.presheaf.map (homOfLE i).op s)
  obtain ⟨b,hb⟩ := iso_local_frame M _ f _ j (M.presheaf.map (homOfLE i).op t)
  have he : a = b := by
    apply X.germToFunctionField_injective (W x)
    apply generic_cancel M (U x.val) f (j p)
    exact (coefficient M V _ _ i j f p s a ha).trans
      (eq.trans (coefficient M V _ _ i j f p t b hb).symm)
  subst b
  exact ha.symm.trans hb

theorem genericValue_injective (line : isLineModule M) :
    Function.Injective (genericValue M) :=
  germ_injective M line ⊤ trivial

end Q473.GermMono2832

noncomputable section

namespace Q473.FormRank2832

open Module KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5000

variable (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k]

-- First localize the polynomial algebra at the generic point, then pass
-- from the purely transcendental subfield to the separable extension.
theorem differential_basis {n : ℕ} (h : Algebra.trdeg k K = n) :
    Nonempty (Basis (Fin n) K Ω[K⁄k]) := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k K
  obtain ⟨e⟩ := Cardinal.eq.mp
    (hx.cardinalMk_eq_trdeg.trans (h.trans (Cardinal.mk_fin n).symm))
  let F := IntermediateField.adjoin k (Set.range x)
  let P := MvPolynomial ι k
  let a := hx.1.aevalEquiv
  let j : P →ₐ[k] F :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))).comp
      a.toAlgHom
  letI : Algebra P F := j.toRingHom.toAlgebra
  letI : IsScalarTower k P F :=
    IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  letI : IsFractionRing P F :=
    IsFractionRing.of_ringEquiv_left a.toRingEquiv (fun _ => rfl)
  letI : Algebra.FormallyEtale P F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let b : Basis ι F Ω[F⁄k] :=
    ((mvPolynomialBasis k ι).baseChange F).map
      (tensorKaehlerEquivOfFormallyEtale k P F)
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  letI : Algebra.IsAlgebraic F K := hx.isAlgebraic_field
  letI : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  exact ⟨((b.baseChange K).map (tensorKaehlerEquivOfFormallyEtale k F K)).reindex e⟩

-- The type is the unfolding of SchemeSetting.PluriForm k K n m.
def pluriFormEquiv {n : ℕ} (h : Algebra.trdeg k K = n) (m : ℕ) :
    TensorPower K m (⋀[K]^n (Ω[K⁄k])) ≃ₗ[K] K := by
  classical
  let b := Classical.choice (differential_basis k K h)
  letI : Module.Finite K Ω[K⁄k] := Module.Finite.of_basis b
  have hd : finrank K Ω[K⁄k] = n := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  let vol : (⋀[K]^n (Ω[K⁄k])) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq (⋀[K]^n (Ω[K⁄k])) K (by rw [exteriorPower.finrank_eq, hd, Nat.choose_self,
      Module.finrank_self])
  exact (PiTensorProduct.congr (R := K)
    (s := fun _ : Fin m => ⋀[K]^n (Ω[K⁄k])) (t := fun _ : Fin m => K)
    (fun _ => vol)).trans (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv

theorem pluriForm_finrank {n : ℕ} (h : Algebra.trdeg k K = n) (m : ℕ) :
    finrank K (TensorPower K m (⋀[K]^n (Ω[K⁄k]))) = 1 :=
  (pluriFormEquiv k K h m).finrank_eq.trans (Module.finrank_self K)

end Q473.FormRank2832

open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open KaehlerDifferential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5000

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π]

-- The right side is SchemeSetting.PluriForm unfolded as in s11_bx2809_1:77.
def FiberComparison (D : X.Modules) (n m : ℕ) : Prop :=
  letI := baseField π
  ∃ e : stalkSpace (linePower D m) (genericPoint X) ≃ₗ[X.functionField]
      TensorPower X.functionField m (⋀[X.functionField]^n (Ω[X.functionField⁄k])),
    ∀ s : Γ(linePower D m,⊤), s ≠ 0 → e (genericValue (linePower D m) s) ≠ 0

theorem compare_fixed (D : X.Modules) (hD : fixedCanonical π D)
    (n m : ℕ) (dim : topologicalKrullDim X = n) : FiberComparison π D n m := by
  letI := baseField π
  obtain ⟨r, hr, td⟩ := function_field_dimension π
  have eq : r = n := by exact_mod_cast hr.symm.trans dim
  subst r
  have line : isLineModule (linePower D m) := by
    intro x
    obtain ⟨U, hx, ⟨f⟩⟩ := hD.1 x
    exact ⟨U, hx, ⟨powerTriv D U f m⟩⟩
  obtain ⟨V, hv, ⟨g⟩⟩ := line (genericPoint X)
  let e := (genericFrame (linePower D m) V hv g).symm.trans
    (Q473.FormRank2832.pluriFormEquiv k X.functionField td m).symm
  refine ⟨e, ?_⟩
  intro s hs
  apply (map_ne_zero_iff e e.injective).mpr
  intro hz
  apply hs
  apply Q473.GermMono2832.genericValue_injective (linePower D m) line
  exact hz.trans (map_zero ((linePower D m).presheaf.germ ⊤ (genericPoint X) trivial).hom).symm

theorem geo_fiber (n m : ℕ) (dim : topologicalKrullDim X = n) :
    ∃ D : X.Modules, fixedCanonical π D ∧ FiberComparison π D n m := by
  obtain ⟨D,hD⟩ := fixed_canonical_exists π
  exact ⟨D,hD,compare_fixed π D hD n m dim⟩

end
end GeoFiber2832
#print axioms GeoFiber2832.geo_fiber
