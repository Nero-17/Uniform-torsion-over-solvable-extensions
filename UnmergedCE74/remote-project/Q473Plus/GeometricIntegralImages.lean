import Q473Plus.PointLayerLift
import Q473Plus.ResiduePointBase
import Q473Plus.Effect.PowerPointEquiv
import Q473Plus.RationalIntegralImages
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

noncomputable def zarhinCoordinates (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = 8*g) :
    LayerCoordinates p (FourPairs (Fin (2*g))) A.Points := by
  apply Classical.choice
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 F).1 A
  apply nonempty_layer_coordinates A ι e
  simp only [FourPairs,Fintype.card_sum,Fintype.card_fin,h]
  omega

noncomputable def zarhinAction (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = 8*g) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
      Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p] :=
  LayerCoordinates.representation (Gal F) (zarhinCoordinates analytic p A h)

set_option maxHeartbeats 1500000 in
theorem geometric_integral_images (analytic : GeometricUniformisation)
    {X : Type}
    (k : X → IntermediateField ℚ (AlgebraicClosure ℚ)) [∀ x, NumberField (k x)]
    (A : ∀ x, AbelianVariety (k x)) (dim : ∀ x, (A x).dim = 8*g)
    (lang : Uniform)
    (bound : ∀ x, Module.finrank ℚ (k x) ≤ d)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x // Module.finrank ℚ (k x) = j.val} → C),
      Cad.ArithmeticModelCharts p I cfg (fun x =>
        (Cad.configurationRep (k x.val) (residueEnumeration (k x.val) x.property)
          ((zarhinAction analytic p (A x.val) (dim x.val)).comp (residueTransport (k x.val) (residueClosure (k x.val))))).range) (∅ : Set QbarField) QmodelField)

    (lift : ∀ i : BoundedVariety g d, ∃ (x : X) (_ : Algebra (k x) i.K)
      (B : AbelianVariety i.K) (_ : B.dim = g) (P : BinaryProduct i.variety B)
      (W : FinitePower P.variety 4) (D : PullbackModel (A x) (residueSpecMap (k x) i.K))
      (f : GroundMap W.variety D.variety), Function.Bijective f.pts) :
    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by


  classical
  choose x alg B hd P W D f bij using lift
  let : ∀ i, Algebra (k (x i)) i.K := alg
  refine rational_integral_images analytic (fun i => allVarietyRep analytic p (B i) (hd i)) k
    (fun y => zarhinAction analytic p (A y) (dim y)) lang ?_ bound charts ?_
  · intro y
    exact LayerCoordinates.continuous_representation (Gal (k y))
      (zarhinCoordinates analytic p (A y) (dim y))
      (hgroup := inferInstanceAs (IsTopologicalGroup
        (AlgebraicClosure (k y) ≃ₐ[k y] AlgebraicClosure (k y))))
      (fun z => (A y).point_stabilizer_isOpen z)
  · intro i
    refine ⟨x i,alg i,?_⟩
    intro n hn
    obtain ⟨q,hq⟩ := Effect.power_point_equiv (P i) (W i)
    let e := (q.trans (AddEquiv.ofBijective (f i).pts (bij i))).trans (residuePointEquiv (D i))
    refine point_layer_lift (Γ := Gal i.K) (Δ := Gal (k (x i)))
      (residueRestriction (k (x i)) i.K)
      (allVarietyCoordinates analytic p i.variety i.dimension)
      (allVarietyCoordinates analytic p (B i) (hd i))
      (zarhinCoordinates analytic p (A (x i)) (dim (x i))) e ?_ hn
    intro s z
    change residuePointEquiv (D i) ((f i).pts (q (s • z))) = _
    rw [hq,(f i).equivariant,residuePointEquiv_smul]
    rfl
end Q473Plus
