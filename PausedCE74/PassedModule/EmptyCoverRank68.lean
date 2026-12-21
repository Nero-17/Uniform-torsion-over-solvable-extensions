import EffectiveComponentCover68
import EmptyComponent65

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.FiniteProof.Strat23Support

theorem emptyCoverRank68 {K : Type} [Field K] {a : Ranked K}
    (ha : AtlasLocal a) (b : a.family.B) :
    let F := ↥(Subtype.val ⁻¹' a.family.total : Set ↥(a.family.π ⁻¹' {b}))
    ∃ S : Finset (Set F), (↑S : Set (Set F)) = irreducibleComponents F ∧
      (S = ∅ ↔ IsEmpty F) ∧
      (S = ∅ → Nat.card F = 0 ∧ b ∉ a.family.π '' a.family.total) ∧
      (b ∈ a.family.base → a.r = 0 → S = ∅) := by
  intro F
  obtain ⟨S, eq, cover, irr, empty⟩ := effectiveComponentCover68 ha b
  have none : S = ∅ → irreducibleComponents F = ∅ := by
    intro e
    rw [← eq, e]
    exact Finset.coe_empty
  refine ⟨S, eq, ⟨fun h => emptyOfNoComponents65 (none h), empty⟩,
    fun h => emptyEffectiveFibre65 a.family.π a.family.total b (none h), ?_⟩
  intro hb hr
  apply empty
  constructor
  intro x
  obtain ⟨C, hc, _⟩ := cover x
  obtain ⟨hi, cl⟩ := irr C hc
  have neg : topologicalKrullDim F < 0 := by
    have hd := a.fibre_dim b hb
    rw [hr, Nat.cast_zero] at hd
    exact hd
  apply (not_le_of_gt neg)
  unfold topologicalKrullDim
  exact Order.krullDim_nonneg_iff.mpr ⟨⟨C, hi, cl⟩⟩

#print axioms emptyCoverRank68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

