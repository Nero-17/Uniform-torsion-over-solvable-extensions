import Q473Plus.OrbitComparison
import Q473Plus.LevelIntegralImages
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
local notation "B₀" => (fun i => (invariantAlgebra (σ i) : Type))
def MarkedFamilyFibres (M : MarkedAffineData A R σ)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field) : Prop :=
    ∀ (x : ClosedFramePoint B₀ d) (φ : x.field →ₐ[ℚ] K)
      (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R x.chart →ₐ[ℚ] L),
      (∀ u, (∀ z, w (z*u) = w z) → u = 1) →
      (∀ r, y r = M.eval x.chart a w r) →
      (IsScalarTower.toAlgHom ℚ K L).comp (φ.comp x.value) =
        y.comp (invariantAlgebra (σ x.chart)).val →
      let _ := φ.toRingHom.toAlgebra
      let V := AffineLifts (σ x.chart) (y.comp (invariantAlgebra (σ x.chart)).val)
      ∃ (X : Type) (_ : MulAction F₃ X) (_ : MulAction (Gal K) X)
        (p : X → V) (q : X → (family x).Points)
        (f : (V₃ → T₃) → (F₃ → L) → A.Points → X),
        (∀ (g : F₃) z, p (g • z) = g • p z) ∧
        Function.Surjective q ∧
        (∀ z t, q z = q t ↔ ∃ g : F₃, g • z = t) ∧
        (∀ (s : Gal K) z, q (s • z) = (show Gal x.field from residueRestriction x.field K s) • q z) ∧
        ∃ h : ∀ z, p (f a w z) = (⟨y,fun _ => rfl⟩ : V),
        Function.Bijective (fun z => (⟨f a w z,h z⟩ : {z // p z = (⟨y,fun _ => rfl⟩ : V)})) ∧
        (∀ z t, q (f a w (z+t)) = q (f a w z) + q (f a w t)) ∧
        (∀ (u : F₃) z, f (fun t => a (u.val *ᵥ t)) (fun t => w (t*u⁻¹)) z = u⁻¹ • f a w z) ∧
        ∀ (s : Gal K) z, f (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))
            (fun t => (show L ≃ₐ[K] L from s) (w t)) (s • z) = s • f a w z

set_option maxHeartbeats 2500000 in
theorem MarkedFamilyFibres.trivialization {M : MarkedAffineData A R σ}
    {family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field}
    (torsor : ∀ (i : J) (q : invariantAlgebra (σ i) →ₐ[ℚ] L)
      (v w : AffineLifts (σ i) q), ∃! g : F₃, g • v = w)
    (h : MarkedFamilyFibres A R σ M family) :
    MarkedTrivialization A R σ M family := by
  intro x φ a w y free he hq
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨X,act,gal,p,q,f,hp,onto,orbit,hgal,atBase,bij,add,move,change⟩ := h x φ a w y free he hq
  let res : Gal K →* Gal x.field := residueRestriction x.field K
  let : DistribMulAction (Gal K) (family x).Points := DistribMulAction.compHom _ res
  let v : AffineLifts (σ x.chart) (y.comp (invariantAlgebra (σ x.chart)).val) :=
    ⟨y,fun _ => rfl⟩
  obtain ⟨e,he,hg⟩ := orbit_comparison (Γ := Gal K) p hp v
    (torsor x.chart _ v) q onto orbit hgal
    ((a : V₃ → T₃),w) (fun u : F₃ => (fun t => a (u.val *ᵥ t),fun t => w (t*u⁻¹)))
    (fun s : Gal K => (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t),
      fun t => (show L ≃ₐ[K] L from s) (w t)))
    (fun t => f t.1 t.2) atBase bij add move change
  exact ⟨fun b z => e (b,z),he,hg⟩
end Q473Plus
