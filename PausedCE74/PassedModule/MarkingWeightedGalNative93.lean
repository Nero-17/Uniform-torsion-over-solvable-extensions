import MarkingWeightedNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

theorem marking_weighted_gal93 {ι : Type}
    (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (weight : (V ≃ₗ[ZMod 3] W) → ι → Ω)
    (hw : ∀ (g : Γ) (r : V ≃ₗ[ZMod 3] W) i, weight (r.trans (σ g)) i = g (weight r i))
    (g : Γ) (p : V ≃ₗ[ZMod 3] W)
    (v : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω)) (i : ι) :
    markingWeighted93 weight (p.trans (σ g)) (postFree91 g g.injective v) i =
      g (markingWeighted93 weight p v i) := by
  unfold markingWeighted93
  rw [map_sum]
  symm
  refine Fintype.sum_equiv (permuteMarking93 (V := V) (σ g)) _ _ ?_
  intro r
  change g (weight r i * v.val (markingRelative93 p r)) =
    weight (r.trans (σ g)) i * g (v.val (markingRelative93 (p.trans (σ g)) (r.trans (σ g))))
  rw [map_mul,hw,relative_gal93]

#print axioms marking_weighted_gal93
end Q473Plus.Lie.Grid.Model
