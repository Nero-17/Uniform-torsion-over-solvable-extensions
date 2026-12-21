import EmptyLeast72
import AtlasStrat23Support
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Strat22 MvPolynomial
set_option backward.isDefEq.respectTransparency false
variable {K B T : Type} [Field K]

theorem chartEmptyRank91 (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (h : Good (chartFamily E g)) :
    (Strat22.size (chartFamily E g)).1 = 0 ↔ IsEmpty (chartFamily E g).X := by
  constructor
  · intro hz
    constructor
    intro x
    have hb : (chartFamily E g).π x ∈ (chartFamily E g).base :=
      subset_closure (show (chartFamily E g).π x ∈ Set.range (chartFamily E g).π from ⟨x,rfl⟩)
    exact ((leastZeroIffEmpty72 h).mp hz _ hb).false ⟨⟨x,rfl⟩,Set.mem_univ _⟩
  · intro he
    apply (leastZeroIffEmpty72 h).mpr
    exact fun _ _ => ⟨fun w => he.false w.val.val⟩

theorem chartParentPositive91 (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (a : Ranked K) (ha : AtlasLocal a) (e : a.family = chartFamily E g)
    (η : (chartFamily E g).X) :
    0 < (Strat22.size (chartFamily E g)).1 ∧ 0 < a.r := by
  have pos : 0 < (Strat22.size (chartFamily E g)).1 :=
    Nat.pos_of_ne_zero fun hz => ((chartEmptyRank91 E g ⟨a,e,ha⟩).mp hz).false η
  exact ⟨pos,lt_of_lt_of_le pos (least a e ha).1⟩

theorem chartEmptyClosure91 (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (h : Good (chartFamily E g)) :
    (Strat22.size (chartFamily E g)).1 = 0 ↔ (chartFamily E g).base = ∅ := by
  rw [chartEmptyRank91 E g h]
  change IsEmpty (chartFamily E g).X ↔ closure (Set.range (chartFamily E g).π) = ∅
  constructor
  · intro he
    have hr : Set.range (chartFamily E g).π = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, rfl⟩
      exact he.false x
    rw [hr, closure_empty]
  · intro hc
    constructor
    intro x
    have hx : (chartFamily E g).π x ∈ closure (Set.range (chartFamily E g).π) :=
      subset_closure ⟨x,rfl⟩
    rw [hc] at hx
    exact hx

#print axioms chartParentPositive91
#print axioms chartEmptyClosure91
end Q473Plus.Effect.FiniteProof.Strat23Support
