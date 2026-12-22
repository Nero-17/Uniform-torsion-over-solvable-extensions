import Q473Plus.LowImages
import Q473Plus.ActualCoordinates
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {g d : ℕ}

noncomputable def allVarietyCoordinates (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (A : AbelianVariety L) (dim : A.dim = g) :
    LayerCoordinates p (Fin (2*g)) A.Points := by
  apply Classical.choice
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 L).1 A
  exact nonempty_layer_coordinates A ι e p _ (by rw [Fintype.card_fin, dim])

noncomputable def allVarietyRep (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (A : AbelianVariety L) (dim : A.dim = g) :
    (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →*
      Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p] :=
  LayerCoordinates.representation (Gal L) (allVarietyCoordinates analytic p A dim)

variable {p : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]
theorem finite_all_variety_images {I : Type 1} (analytic : GeometricUniformisation)
    (L : I → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)]
    (A : ∀ i, AbelianVariety (L i))
    (dim : ∀ i, (A i).dim = g)
    (degree : ∀ i, Module.finrank ℚ (L i) ≤ d)
    (dual : ∀ i, (AlgebraicClosure (L i) ≃ₐ[L i] AlgebraicClosure (L i)) →*
      Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K)
    (lift : ∀ i : I, ∃ (x : X) (_ : Algebra (k x) (L i))
        (f : (L i) →ₐ[k x] AlgebraicClosure (k x))
        (e : AlgebraicClosure (L i) ≃+* AlgebraicClosure (k x))
        (b : Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]),
        (∀ a, e (algebraMap (L i) _ a) = f a) ∧
        ∀ (s : AlgebraicClosure (L i) ≃ₐ[(L i)] AlgebraicClosure (L i)) (u : AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)),
          (∀ z, e (s z) = u (e z)) →
          b * fourPairRep (allVarietyRep analytic p (A i) (dim i)) (dual i) s = τ x u * b) :
    ∃ n : ℕ, ∃ code : I → Fin n, ∀ i j, code i = code j →
      ∃ (u : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) (f : (allVarietyRep analytic p (A i) (dim i)).range ≃* (allVarietyRep analytic p (A j) (dim j)).range),
        ∀ z, u * z.val = (f z).val * u := by
  exact finite_images_of_betti_lift L degree (fun i => allVarietyRep analytic p (A i) (dim i))
    dual k τ cont lang t ht K r hr deg bound real lift
end Q473Plus

