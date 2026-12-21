import MarkedBranchDegreeNative66
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge Q473Plus.Effect.Atlas

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem equivariant_branch_degree66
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
    (frame : (Fin (2*B.dim) → ZMod (3^1)) → B.sections (CMBasePoint Ω))
    (full : Set.range frame = Set.range (layerPoint (layers B) 1))
    (label : ((Fin (2*B.dim) → ZMod (3^1)) → B.sections (CMBasePoint Ω)) → β → Ω)
    (inj : ∀ h : H, label (fun z => h • frame z) = label frame → (fun z => h • frame z) = frame)
    (atFrame : label frame = w ∘ target)
    (equivariant : ∀ (g : Γ) i,
      label (fun v => q g • frame v) i = g (label frame i)) :
    let L := IntermediateField.adjoin K (Set.range (w ∘ source))
    FiniteDimensional K L ∧ Module.finrank K L ≤ 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      L.fixingSubgroup = ((LayerCoordinates.representation H (layers B)).comp q).ker := by
  refine marked_branch_degree66 B comparison q cont u realize layers hc hp a c one hone
    w hw source target sound ?_
  intro g
  constructor
  · intro fixed i
    have hf : (fun v => q g • frame v) = frame := by
      funext v
      obtain ⟨z,hz⟩ := (show frame v ∈ Set.range (layerPoint (layers B) 1) by
        rw [← full]; exact ⟨v,rfl⟩)
      change q g • frame v = frame v
      rw [← hz, fixed]
    change g ((w ∘ target) i) = (w ∘ target) i
    rw [← atFrame, ← equivariant, hf]
  · intro fixed v
    have hf : (fun z => q g • frame z) = frame := by
      apply inj (q g)
      funext i
      rw [equivariant, atFrame]
      exact fixed i
    obtain ⟨z,hz⟩ := (show layerPoint (layers B) 1 v ∈ Set.range frame by
      rw [full]; exact ⟨v,rfl⟩)
    rw [← hz]
    exact congrFun hf z

#print axioms equivariant_branch_degree66
end Q473Plus.Lie.Grid.Model

