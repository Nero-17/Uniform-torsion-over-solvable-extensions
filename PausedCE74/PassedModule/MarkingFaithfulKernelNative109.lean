import MarkingConjugateRepNative109
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


theorem marking_rep_ker109 (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (p : V ≃ₗ[ZMod 3] W) :
    (markingRep109 σ p).ker = σ.ker := by
  ext g
  change markingRep109 σ p g = 1 ↔ σ g = 1
  constructor
  · intro h
    have he := marking_rep_transport109 σ p g
    rw [h] at he
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    exact (congrArg (fun f : V ≃ₗ[ZMod 3] W => f x) he).symm
  · intro h
    change markingRelative93 p (p.trans (σ g)) = 1
    rw [h]
    ext x
    exact p.symm_apply_apply x

theorem marking_rep_change_ker109 (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (p : V ≃ₗ[ZMod 3] W) (u : V ≃ₗ[ZMod 3] V) :
    (markingRep109 σ (markingRight90 p u)).ker = (markingRep109 σ p).ker :=
  (marking_rep_ker109 σ _).trans (marking_rep_ker109 σ p).symm

#print axioms marking_rep_change_ker109
end Q473Plus.Lie.Grid.Model
