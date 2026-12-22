import Q473Plus.MarkedAtlasPoint
open AlgebraicGeometry
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace Matrix
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {g d : ℕ}

variable {p : ℕ} [Fact p.Prime]
local notation "QbarField" => AlgebraicClosure ℚ
local notation "QbaseField" => IntermediateField.adjoin ℚ (∅ : Set QbarField)
local notation "QmodelField" => (⊥ : IntermediateField QbaseField QbarField)


open Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))
variable [∀ i, Algebra.FiniteType ℚ (R i)]
local notation "B₁" => levelQuotient R σ
def AtlasFibres (family : ∀ x : ClosedFramePoint B₁ d, AbelianVariety x.field)
    (S : Scheme) (chart : ∀ i, Spec (CommRingCat.of (R i)) ⟶ S) [∀ i, IsOpenImmersion (chart i)]
    (change : F₃ → (S ⟶ S))
    : Prop :=
    ∃ point : (V₃ ≃+ T₃) → (Spec (CommRingCat.of L) ⟶ S),
    (∀ (a : V₃ ≃+ T₃) (s : L ≃ₐ[K] L) (u : F₃),
      (∀ z, a (u.val *ᵥ z) = (specAction s ≫
        (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) →
      Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ point a = point a ≫ change u) ∧
    ∀ M : OneMarking A R σ, specPointEquiv _ _ M.value ≫ chart M.i = point M.base →
      SpecLevelFamilyFibres A R σ (levelRefinement R σ) M family

set_option maxHeartbeats 2500000 in
theorem atlas_images (analytic : GeometricUniformisation)
    (hm : m = 8*g)
    (family : ∀ x : ClosedFramePoint B₁ d, AbelianVariety x.field)
    (dim : ∀ x, (family x).dim = 8*g)
    (lang : Uniform)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x : ClosedFramePoint B₁ d // Module.finrank ℚ x.field = j.val} → C),
      Cad.RationalModelCharts p I cfg (fun x =>
        (Cad.configurationRep x.val.field (residueEnumeration x.val.field x.property)
          ((zarhinAction analytic p (family x.val) (dim x.val)).comp (residueTransport x.val.field (residueClosure x.val.field)))).range) (∅ : Set QbarField) QmodelField)

    (principal : ∀ {F : Type} [Field F] [NumberField F], AbelianVariety F → Prop)
    (zarhin : ∀ i : BoundedVariety g d, ∃ (V : AbelianVariety i.K) (_ : V.dim = g)
      (P : BinaryProduct i.variety V) (W : FinitePower P.variety 4), principal W.variety)
    (S : Scheme) (chart : ∀ i, Spec (CommRingCat.of (R i)) ⟶ S) [∀ i, IsOpenImmersion (chart i)]
    (change : F₃ → (S ⟶ S))
    (compatible : ∀ i u, Spec.map (CommRingCat.ofHom (σ i u).toRingEquiv.toRingHom) ≫
      chart i = chart i ≫ change u)
    (cover : ∀ z : S, ∃ i, z ∈ Set.range (chart i))
    (moduli : ∀ {F : Type} [Field F] [NumberField F] (W : AbelianVariety F),
      W.dim = m → principal W → AtlasFibres W R σ family S chart change) :
    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by


  refine spec_marking_images R σ analytic hm family dim lang charts principal zarhin ?_
  intro F field nf W hw hp
  obtain ⟨point,natural,fib⟩ := moduli W hw hp
  obtain ⟨M,e⟩ := marked_point_of_atlas W R σ analytic hw S chart change compatible point cover natural
  exact ⟨M,fib M e⟩
end Q473Plus
