import Q473Plus.ClosedFramePoint
import Q473Plus.GeometricIntegralImages
import Q473Plus.Cad.NumberFieldCad
import Q473Plus.Cad.RationalModelCharts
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
def QuotientCoordinates {J : Type} (B : J → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℚ (B i)]
    (represented : ∀ i, (B i →ₐ[ℚ] AlgebraicClosure K) → Prop) : Prop :=
    ∀ (a : V₃ ≃+ T₃) (w : F₃ → AlgebraicClosure K),
      (∀ u, (∀ x, w (x*u) = w x) → u = 1) →
      ∃ (i : J) (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
        (shift : F₃ → R ≃ₐ[ℚ] R) (q : B i →ₐ[ℚ] R)
        (eval : (V₃ → T₃) → (F₃ → AlgebraicClosure K) → R → AlgebraicClosure K),
        (∀ u b, shift u (q b) = q b) ∧
        (∃ y : R →ₐ[ℚ] AlgebraicClosure K, represented i (y.comp q) ∧ ∀ r, y r = eval a w r) ∧
        (∀ (s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) r,
          s (eval a w r) = eval (fun z => specAction s ≫
              (show geometricSpec K ⟶ torsionScheme A 3 1 from a z)) (fun x => s (w x)) r) ∧
        (∀ (u : F₃) r, eval (fun z => a (u.val *ᵥ z)) (fun x => w (x*u⁻¹)) r =
          eval a w (shift u r))

set_option maxHeartbeats 2200000 in
theorem framed_integral_images (analytic : GeometricUniformisation)
    {J : Type} (B : J → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℚ (B i)]
    (family : ∀ x : ClosedFramePoint B d, AbelianVariety x.field)
    (dim : ∀ x, (family x).dim = 8*g)
    (lang : Uniform)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x : ClosedFramePoint B d // Module.finrank ℚ x.field = j.val} → C),
      Cad.RationalModelCharts p I cfg (fun x =>
        (Cad.configurationRep x.val.field (residueEnumeration x.val.field x.property)
          ((zarhinAction analytic p (family x.val) (dim x.val)).comp (residueTransport x.val.field (residueClosure x.val.field)))).range) (∅ : Set QbarField) QmodelField)

    (principal : ∀ {F : Type} [Field F] [NumberField F], AbelianVariety F → Prop)
    (zarhin : ∀ i : BoundedVariety g d, ∃ (V : AbelianVariety i.K) (_ : V.dim = g)
      (P : BinaryProduct i.variety V) (W : FinitePower P.variety 4), principal W.variety)
    (moduli : ∀ {F : Type} [Field F] [NumberField F] (W : AbelianVariety F),
      W.dim = 8*g → principal W →
      ∃ represented : ∀ i, (B i →ₐ[ℚ] AlgebraicClosure F) → Prop,
        QuotientCoordinates (m := 8*g) W B represented ∧
        ∀ (x : ClosedFramePoint B d) (φ : x.field →ₐ[ℚ] F),
          represented x.chart ((IsScalarTower.toAlgHom ℚ F (AlgebraicClosure F)).comp (φ.comp x.value)) →
          let _ := φ.toRingHom.toAlgebra
          ∃ (D : PullbackModel (family x) (residueSpecMap x.field F))
            (f : GroundMap W D.variety), Function.Bijective f.pts) :
    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by


  let : Countable QbarField := Cad.countable_qbar
  refine geometric_integral_images analytic (fun x : ClosedFramePoint B d => x.field)
    family dim lang (fun x => x.degree) ?_ ?_
  · intro j
    obtain ⟨I,C,dec,fin,top,noeth,cfg,chart⟩ := charts j
    exact ⟨I,C,dec,fin,top,noeth,cfg,chart.toSpectrum.toArithmetic⟩
  intro i
  obtain ⟨V,hV,P,W,hW⟩ := zarhin i
  have h : W.variety.dim = 8*g := by rw [W.dim,P.dim,i.dimension,hV]; omega
  obtain ⟨rep,coords,desc⟩ := moduli W.variety h hW
  obtain ⟨x,φ,hr⟩ := rational_frame_point W.variety analytic h i.degree B rep coords
  exact ⟨x,φ.toRingHom.toAlgebra,V,hV,P,W,desc x φ hr⟩
end Q473Plus
