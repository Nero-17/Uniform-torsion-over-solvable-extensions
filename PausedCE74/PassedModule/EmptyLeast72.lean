import EmptyCoverRank68
import AtlasStrat23FibreDrop

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

theorem leastZeroIffEmpty72 {K : Type} [Field K] {G : GeometricFamily K}
    (h : Good G) :
    (size G).1 = 0 ↔ ∀ b ∈ G.base,
      IsEmpty ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) := by
  constructor
  · intro hz
    obtain ⟨a, rfl, ha, e⟩ := attained h
    intro b hb
    obtain ⟨S, _, iffEmpty, _, zero⟩ := emptyCoverRank68 ha b
    exact iffEmpty.mp (zero hb ((congrArg Prod.fst e).trans hz))
  · intro empty
    apply Nat.eq_zero_of_le_zero
    apply leastFibreBound h 0
    intro b hb
    have he := empty b hb
    unfold topologicalKrullDim
    have bot : Order.krullDim (TopologicalSpace.IrreducibleCloseds
        ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b}))) = ⊥ := by
      apply Order.krullDim_eq_bot_iff.mpr
      constructor
      intro Z
      obtain ⟨x, _⟩ := Z.isIrreducible.1
      exact he.false x
    rw [bot, Nat.cast_zero]
    exact WithBot.bot_lt_coe (0 : ENat)

theorem leastZeroOnMissedOpen72 {K : Type} [Field K] {G : GeometricFamily K}
    (h : Good G) (V : Set G.B) (inside : G.π '' G.total ⊆ V)
    (miss : ∀ b ∈ G.base, b ∈ V → b ∉ G.π '' G.total) : (size G).1 = 0 := by
  apply (leastZeroIffEmpty72 h).mpr
  intro b hb
  constructor
  intro w
  have hw : b ∈ G.π '' G.total := ⟨w.val.val, w.property, w.val.property⟩
  exact miss b hb (inside hw) hw

#print axioms leastZeroIffEmpty72
#print axioms leastZeroOnMissedOpen72
end Q473Plus.Effect.FiniteProof.Strat22
