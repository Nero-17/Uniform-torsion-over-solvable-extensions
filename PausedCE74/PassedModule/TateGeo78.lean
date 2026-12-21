import TateGeo68
import TateGeo69

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix
open Q473Plus.Cad.LevelThree

variable {p g d : ℕ} [Fact p.Prime]
local notation "Idx78" => FourPairs (Fin (2*g))
local notation "Ambient78" => Matrix.GeneralLinearGroup Idx78 ℤ_[p]

theorem integralTypes_of_product_common_basis78
    (analytic : GeometricUniformisation)
    (B : ∀ i : Member g d, AbelianVariety i.K)
    (dim : ∀ i, (B i).dim = i.variety.dim)
    (P : ∀ i : Member g d, BinaryProduct i.variety (B i))
    (W : ∀ i : Member g d, FinitePower (P i).variety 4)
    (S : Set (Subgroup Ambient78)) (fin : S.Finite)
    (fibres : ∀ i : Member g d,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ (D : AbelianVariety K) (coord : LayerCoordinates p Idx78 D.Points),
          Continuous (LayerCoordinates.representation (Gal K) coord) ∧
          (LayerCoordinates.representation (Gal K) coord).range ∈ S ∧
          ∃ (e : i.K ≃+* E) (C : AbelianVariety E)
            (u : (W i).variety.Points ≃+ C.Points) (v : C.Points ≃+ D.Points)
            (basis : LayerCoordinates p Idx78 C.Points),
            (∀ (s : Gal i.K) (x : (W i).variety.Points), u (s • x) = gal20 e s • u x) ∧
            (∀ (t : Gal E) (x : C.Points), v (t • x) = (show Gal K from (restriction26 E t).val) • v x) ∧
            ∀ y, geometricBasis27 C basis y =
              geometricBasis27 D coord (geo44Tower C D v p y)) :
    IntegralTypes g d p :=
  integralTypes_of_common_basis69 analytic B (fun i => (W i).variety) dim
    (fun i => zarhin_product50 (p := p) analytic i (B i) (dim i) (P i) (W i)) S fin fibres

end Q473Plus

