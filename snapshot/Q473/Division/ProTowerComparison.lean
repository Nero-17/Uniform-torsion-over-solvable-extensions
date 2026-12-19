import Q473.Division.CyclotomicTower
import Q473.Division.ProCriterion
import Q473.ModelBridge.Continuity

namespace Q473.Division

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The finite continuous quotient condition is unchanged on passing from
the mod-p cyclotomic kernel to the kernel of the entire cyclotomic tower. -/
theorem proPOver_tower_iff {p : ℕ} [Fact p.Prime] {T : ℕ → Type} [∀ n, Finite (T n)]
    (χ : G →* (ZMod p)ˣ) (ψ : ∀ n : ℕ, G →* (ZMod (p^(n+1)))ˣ)
    (hχ : IsClosed (χ.ker : Set G))
    (hψ : ∀ n, (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).comp (ψ n) = χ)
    (hanti : Antitone fun n => (ψ n).ker)
    (hclosed : ∀ n, IsClosed ((ψ n).ker : Set G))
    (ρ : ∀ n, G →* Equiv.Perm (T n))
    (hρ : Antitone (fun n => (ρ n).ker))
    (ho : ∀ n, IsOpen ((ρ n).ker : Set G))
    (hc : ∀ n, IsClosed ((ρ n).ker : Set G)) :
    ProPOver.{0,0} p χ.ker (divisionKernel ρ) ↔
      ProPOver.{0,0} p (⨅ i, (ψ i).ker) (divisionKernel ρ) := by
  have hker : (MonoidHom.pi ψ).ker = ⨅ i, (ψ i).ker := by
    apply Subgroup.ext
    intro g
    rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
    exact funext_iff
  have htower : IsClosed ((MonoidHom.pi ψ).ker : Set G) := by
    rw [hker, Subgroup.coe_iInf]
    exact isClosed_iInter hclosed
  letI : CompactSpace χ.ker := isCompact_iff_compactSpace.mp hχ.isCompact
  letI : CompactSpace (MonoidHom.pi ψ).ker := isCompact_iff_compactSpace.mp htower.isCompact
  have hpre (n : ℕ) (S : Set (Equiv.Perm (T n))) : IsOpen ((ρ n) ⁻¹' S) := by
    letI : TopologicalSpace (Equiv.Perm (T n)) := ⊥
    letI : DiscreteTopology (Equiv.Perm (T n)) := ⟨rfl⟩
    exact (isOpen_discrete S).preimage (Q473.ModelBridge.continuous_of_open_ker (ρ n) (ho n))
  refine (proPOver_iff_levels (p := p) χ ρ hρ ho hc).trans ?_
  refine (cyclotomic_levels_iff χ ψ hψ hanti hclosed ρ hpre).trans ?_
  rw [← hker]
  exact (proPOver_iff_levels (p := p) (MonoidHom.pi ψ) ρ hρ ho hc).symm

end Q473.Division
