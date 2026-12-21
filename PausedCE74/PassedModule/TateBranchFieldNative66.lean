import GroundFixedFieldNative64
import ActualFrameLayersNative42

namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge
variable {K : Type} [Field K] [NumberField K]
    (B : AbelianVariety (AlgebraicClosure K))
    {H : Type} [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
local notation "T" => CMBasePoint (AlgebraicClosure K)
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem tate_branch_field66 [DistribMulAction H (B.sections T)]
    (comparison : ComplexComparisonAll) (q : Γ →* H) (cont : Continuous q)
    (u : H → GroundMap B B) (realize : ∀ h x, (u h).app T x = h • x)
    (layers : ∀ D : AbelianVariety (AlgebraicClosure K),
      LayerCoordinates 3 (Fin (2*D.dim)) (D.sections T)) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ Module.finrank K F ≤ 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ K * 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      F.fixingSubgroup = ((LayerCoordinates.representation H (layers B)).comp q).ker ∧
      ∀ g : Γ, g ∈ F.fixingSubgroup ↔
        ∀ v, q g • layerPoint (layers B) 1 v = layerPoint (layers B) 1 v := by
  obtain ⟨F,hd,hb,ha,he⟩ := ground_fixed_field64 B comparison q cont u
    (fun x => (realize 1 x).trans (one_smul H x))
    (fun g h x => by rw [realize, realize, realize, mul_smul])
  have mark (g : Γ) : g ∈ F.fixingSubgroup ↔
      ∀ v, q g • layerPoint (layers B) 1 v = layerPoint (layers B) 1 v := by
    rw [he]
    constructor
    · intro fixed v
      exact (realize (q g) _).symm.trans (fixed _)
    · intro fixed x
      rw [realize]
      refine actual_closed_frame_native48 B layers (q g) (isOfFinOrder_of_finite _)
        (actionDifference48 B (u (q g))) ?_ fixed x
      intro y
      exact congrArg (fun z : B.sections T => z - y) (realize (q g) y)
  refine ⟨F,hd,hb,ha,?_,mark⟩
  ext g
  rw [mark]
  change _ ↔ LayerCoordinates.representation H (layers B) (q g) = 1
  constructor
  · exact actual_frame_three_native42 (layers B) (q g) (isOfFinOrder_of_finite _)
  · intro h v
    rw [← layerPoint_representation_action H (layers B) 1 (by decide) (q g) v, h]
    change layerPoint (layers B) 1 (((PadicInt.toZModPow (p := 3) 1).mapMatrix
      (1 : Matrix (Fin (2*B.dim)) (Fin (2*B.dim)) ℤ_[3])).mulVec v) = _
    rw [map_one, Matrix.one_mulVec]

#print axioms tate_branch_field66
end Q473Plus.Lie.Grid.Model
