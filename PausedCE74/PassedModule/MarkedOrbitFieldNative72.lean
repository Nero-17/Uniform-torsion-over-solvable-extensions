import MarkedBranchDegreeNative66
import ClosedLayersNative58
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge Q473Plus.Effect.Atlas

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem marked_orbit_field72
    (B : AbelianVariety Ω) {H : Type} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H]
    [DistribMulAction H (B.sections (CMBasePoint Ω))]
    (comparison : ComplexComparisonAll) (q : Γ →* H) (cont : Continuous q)
    (u : H → GroundMap B B) (realize : ∀ h x, (u h).app (CMBasePoint Ω) x = h • x)
    {R P α β : Type} {n : ℕ}
    {equiv : P → P → Prop} {codes : P → (α → Ω) → Prop}
    {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (a : Test R (Fin n)) (c : R → K) (one : R) (hone : c one = 1)
    (w : Fin n → Ω) (hw : a.holds c w) (source : α → Fin n) (target : β → Fin n)
    (sound : ∀ v : Fin n → Ω, a.holds c v →
      ∃ p, codes p (v ∘ source) ∧ points p (v ∘ target))
    (label : (↥(killedBy (B.sections (CMBasePoint Ω)) 3 1) →
      B.sections (CMBasePoint Ω)) → β → Ω)
    (atBase : label (fun x => x.val) = w ∘ target)
    (separate : ∀ h : H, label (fun x => h • x.val) = label (fun x => x.val) →
      ∀ x : killedBy (B.sections (CMBasePoint Ω)) 3 1, h • x.val = x.val)
    (equivariant : ∀ (g : Γ) i, label (fun x => q g • x.val) i = g (w (target i))) :
    let L := IntermediateField.adjoin K (Set.range (w ∘ source))
    FiniteDimensional K L ∧ Module.finrank K L ≤ 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * 3 ^ ((2*B.dim)*(2*B.dim)) ∧
      (∀ g : Γ, g ∈ L.fixingSubgroup ↔
        ∀ x : killedBy (B.sections (CMBasePoint Ω)) 3 1, q g • x.val = x.val) ∧
      ∃ E : LayerCoordinates 3 (Fin (2*B.dim)) (B.sections (CMBasePoint Ω)),
        L = IntermediateField.fixedField ((LayerCoordinates.representation H E).comp q).ker := by
  obtain ⟨layers⟩ := closed_layers58 comparison K
  have mark (g : Γ) : (∀ x : killedBy (B.sections (CMBasePoint Ω)) 3 1, q g • x.val = x.val) ↔
      ∀ i, g (w (target i)) = w (target i) := by
    constructor
    · intro h i
      have fixed : (fun x : killedBy (B.sections (CMBasePoint Ω)) 3 1 => q g • x.val) =
          (fun x => x.val) := funext h
      change g (w (target i)) = (w ∘ target) i
      rw [← equivariant, fixed, atBase]
    · intro h
      apply separate (q g)
      funext i
      rw [equivariant, atBase]
      exact h i
  have via (g : Γ) : (∀ v, q g • layerPoint (layers B) 1 v = layerPoint (layers B) 1 v) ↔
      ∀ x : killedBy (B.sections (CMBasePoint Ω)) 3 1, q g • x.val = x.val := by
    constructor
    · intro h x
      obtain ⟨v,hv⟩ := layerPoint_onto (layers B) 1 x.val x.property
      rw [← hv, h]
    · intro h v
      exact h ⟨_,layerPoint_killed (layers B) 1 v⟩
  obtain ⟨F,hd,hb,ha,hk,hm⟩ := tate_branch_field66 B comparison q cont u realize layers
  have fixes (g : Γ) := (hm g).trans (via g)
  have he := marked_adjoin66 F (w ∘ target) (fun g => (fixes g).trans (mark g))
  have eq := (Test.quotient_fields hc hp a c one hone w hw source target sound).trans he
  dsimp only
  rw [eq]
  refine ⟨hd,hb,ha,fixes,layers B,?_⟩
  rw [← hk, InfiniteGalois.fixedField_fixingSubgroup]

#print axioms marked_orbit_field72
end Q473Plus.Lie.Grid.Model
