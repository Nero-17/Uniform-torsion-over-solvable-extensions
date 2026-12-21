import TateBranchFieldNative66
import Q473Plus.Effect.BranchFields

namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge Q473Plus.Effect.Atlas

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem marked_adjoin66 {β : Type} (F : IntermediateField K Ω)
    (y : β → Ω)
    (detect : ∀ g : Γ, g ∈ F.fixingSubgroup ↔ ∀ i, g (y i) = y i) :
    IntermediateField.adjoin K (Set.range y) = F := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    exact fun g => (detect g.val).mp g.property i
  · let L := IntermediateField.adjoin K (Set.range y)
    have sub : L.fixingSubgroup ≤ F.fixingSubgroup := by
      intro g hg
      apply (detect g).mpr
      intro i
      exact (IntermediateField.mem_fixingSubgroup_iff L g).mp hg (y i)
        (IntermediateField.subset_adjoin K (Set.range y) ⟨i,rfl⟩)
    change F ≤ L
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun g => (IntermediateField.mem_fixingSubgroup_iff F g.val).mp (sub g.property) x hx

theorem marked_branch_degree66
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
      ∀ i, g (w (target i)) = w (target i)) :
    let L := IntermediateField.adjoin K (Set.range (w ∘ source))
    FiniteDimensional K L ∧ Module.finrank K L ≤ 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      L.fixingSubgroup = ((LayerCoordinates.representation H (layers B)).comp q).ker := by
  obtain ⟨F,hd,hb,ha,hk,hm⟩ := tate_branch_field66 B comparison q cont u realize layers
  have he := marked_adjoin66 F (w ∘ target) (fun g => (hm g).trans (encode g))
  have eq := (Test.quotient_fields hc hp a c one hone w hw source target sound).trans he
  dsimp only
  rw [eq]
  exact ⟨hd,hb,ha,hk⟩

#print axioms marked_branch_degree66
end Q473Plus.Lie.Grid.Model

