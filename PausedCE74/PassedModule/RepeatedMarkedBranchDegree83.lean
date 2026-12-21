import MarkedBranchDegreeNative66
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge Q473Plus.Effect.Atlas

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem repeated_marked_branch_degree83
    (B : AbelianVariety Ω) {H : Type} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H]
    [DistribMulAction H (B.sections (CMBasePoint Ω))]
    (comparison : ComplexComparisonAll) (q : Γ →* H) (cont : Continuous q)
    (u : H → GroundMap B B) (realize : ∀ h x, (u h).app (CMBasePoint Ω) x = h • x)
    (layers : ∀ D : AbelianVariety Ω,
      LayerCoordinates 3 (Fin (2*D.dim)) (D.sections (CMBasePoint Ω)))
    {R P α β : Type} {n : ℕ}
    {equiv : P → P → Prop} {codes : P → (α → Ω) → Prop}
    {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (a : Test R (Fin n)) (c : R → K) (one : R) (hone : c one = 1)
    (w : Fin n → Ω) (hw : a.holds c w) (source : α → Fin n) (target : β → Fin n)
    (sound : ∀ v : Fin n → Ω, a.holds c v →
      ∃ p, codes p (v ∘ source) ∧ points p (v ∘ target))
    (encode : ∀ g : Γ, (∀ v, q g • layerPoint (layers B) 1 v = layerPoint (layers B) 1 v) ↔
      ∀ i, g (w (target i)) = w (target i))
    {γ : Type} (indices : γ → α) (covers : Function.Surjective indices) :
    let L := IntermediateField.adjoin K (Set.range ((w ∘ source) ∘ indices))
    FiniteDimensional K L ∧ Module.finrank K L ≤ 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      L.fixingSubgroup = ((LayerCoordinates.representation H (layers B)).comp q).ker := by
  have he : Set.range ((w ∘ source) ∘ indices) = Set.range (w ∘ source) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨indices i,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨i,rfl⟩ := covers a
      exact ⟨i,rfl⟩
  dsimp only
  rw [he]
  exact marked_branch_degree66 B comparison q cont u realize layers hc hp
    a c one hone w hw source target sound encode

end Q473Plus.Lie.Grid.Model
