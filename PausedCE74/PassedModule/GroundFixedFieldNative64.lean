import GroundFiniteFactorNative62
import Q473Plus.Lie.PrincipalField

namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K]
    (B : AbelianVariety (AlgebraicClosure K))
    {H : Type} [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]

local notation "T" => CMBasePoint (AlgebraicClosure K)
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem ground_fixed_field64 (comparison : ComplexComparisonAll)
    (q : Γ →* H) (continuous : Continuous q)
    (u : H → GroundMap B B)
    (one : ∀ x, (u 1).app T x = x)
    (mul : ∀ g h x, (u (g*h)).app T x = (u g).app T ((u h).app T x)) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ Module.finrank K F ≤ 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ K * 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      ∀ g : Γ, g ∈ F.fixingSubgroup ↔ ∀ x, (u (q g)).app T x = x := by
  let V := ((ground_action62 B u one mul).comp q).ker
  have ho : IsOpen (V : Set Γ) :=
    (isOpen_discrete ((ground_action62 B u one mul).ker : Set H)).preimage continuous
  let C : ClosedSubgroup Γ := ⟨V,V.isClosed_of_isOpen ho⟩
  let F := IntermediateField.fixedField V
  have hf : F.fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField C
  have hd : FiniteDimensional K F := by
    apply (InfiniteGalois.isOpen_iff_finite F).mp
    rw [hf]
    exact ho
  have hb : Module.finrank K F ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hf]
    exact ground_finite_factor62 B comparison q u one mul
  refine ⟨F,hd,hb,?_,?_⟩
  · rw [← Module.finrank_mul_finrank ℚ K F]
    exact Nat.mul_le_mul_left _ hb
  · intro g
    rw [hf]
    change ground_action62 B u one mul (q g) = 1 ↔ _
    constructor
    · intro he x
      exact congrArg (fun z : (AddMonoid.End (B.sections T))ˣ => z.val x) he
    · intro h
      apply Units.ext
      apply AddMonoidHom.ext
      exact h

#print axioms ground_fixed_field64
end Q473Plus.Lie.Grid.Model
