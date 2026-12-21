import MarkedOrbitCountNative83
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge Q473Plus.Effect.Atlas

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem marked_image_degree83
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
    {d : ℕ} (degreeK : Module.finrank ℚ K ≤ d)
    (equivariant : ∀ (g : Γ) i, label (fun x => q g • x.val) i = g (w (target i))) :
    let L := IntermediateField.adjoin K (Set.range (w ∘ source))
    let orbit := Set.range (fun g : Γ => fun i => g (w (target i)))
    let image := Set.range (fun h : q.range => label (fun x => h.val • x.val))
    image = orbit ∧ image.Finite ∧ Nat.card image = Module.finrank K L ∧
      Module.finrank ℚ L ≤ d * Nat.card image ∧
      Module.finrank ℚ L ≤ d * 3 ^ ((2*B.dim)*(2*B.dim)) := by
  obtain ⟨hf,he,hb⟩ := marked_orbit_count83 B comparison q cont u realize
    hc hp a c one hone w hw source target sound label atBase separate equivariant
  let L := IntermediateField.adjoin K (Set.range (w ∘ source))
  let orbit := Set.range (fun g : Γ => fun i => g (w (target i)))
  let image := Set.range (fun h : q.range => label (fun x => h.val • x.val))
  have same : image = orbit := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨h,g,rfl⟩,rfl⟩
      exact ⟨g,(funext (equivariant g)).symm⟩
    · rintro _ ⟨g,rfl⟩
      exact ⟨⟨q g,g,rfl⟩,funext (equivariant g)⟩
  have absolute : Module.finrank ℚ L ≤ d * Nat.card orbit := by
    rw [← Module.finrank_mul_finrank ℚ K L]
    exact Nat.mul_le_mul degreeK he.ge
  have fi : image.Finite := same.symm ▸ (show orbit.Finite from hf)
  have ci : Nat.card image = Nat.card orbit := congrArg (fun s : Set (β → Ω) => Nat.card s) same
  exact ⟨same,fi,ci.trans he,absolute.trans (Nat.mul_le_mul_left d ci.ge),
    absolute.trans (Nat.mul_le_mul_left d hb)⟩

#print axioms marked_image_degree83
end Q473Plus.Lie.Grid.Model
