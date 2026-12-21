import MarkingDiagonalGalNative104
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_graph_action108
    (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (desc : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
      a (p.trans (σ g)) = postFree91 g g.injective (a p))
    (shift : ∀ p u, a (markingRight90 p u) = shiftFree91 (a p) u) :
    (∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
      diagonalGal104 σ g (p,a p) = (p.trans (σ g),a (p.trans (σ g)))) ∧
    (∀ p u, diagonal104 (p,a p) u = (markingRight90 p u,a (markingRight90 p u))) := by
  exact ⟨fun g p => Prod.ext rfl (desc g p).symm,
    fun p u => Prod.ext rfl (shift p u).symm⟩

theorem marking_graph_stable108
    (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (desc : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
      a (p.trans (σ g)) = postFree91 g g.injective (a p))
    (shift : ∀ p u, a (markingRight90 p u) = shiftFree91 (a p) u)
    (y : MarkingPair104 V W Ω) (hy : y ∈ Set.range (fun p => (p,a p))) :
    (∀ g : Γ, diagonalGal104 σ g y ∈ Set.range (fun p => (p,a p))) ∧
    (∀ u, diagonal104 y u ∈ Set.range (fun p => (p,a p))) := by
  obtain ⟨p,rfl⟩ := hy
  obtain ⟨hg,hu⟩ := marking_graph_action108 σ a desc shift
  exact ⟨fun g => ⟨_,(hg g p).symm⟩,fun u => ⟨_,(hu p u).symm⟩⟩

#print axioms marking_graph_stable108
end Q473Plus.Lie.Grid.Model
