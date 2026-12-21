import R12

namespace Q473Plus.Audit.W06

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem specialised_stabilizers {r : ℕ} (s : Fin r → Γ)
    (hd : Dense (Subgroup.closure (Set.range s) : Set Γ))
    {P X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [ContinuousSMul G X]
    (D : P → Type*) [∀ i, Group (D i)]
    (specialise : ∀ i, D i →* G) (point : P → X)
    (identifies : ∀ i, (specialise i).range = MulAction.stabilizer G (point i))
    (f : Γ →* G) (hf : Continuous f)
    (B : ℕ) (hb : ∀ i, (specialise i).range.index ≤ B) :
    (Set.range (fun i => (MulAction.stabilizer G (point i)).comap f)).Finite ∧
    Nat.card (Set.range (fun i => (MulAction.stabilizer G (point i)).comap f)) ≤
      ∑ j : Fin B, (j.val.succ.factorial)^r := by
  have opened : ∀ i, IsOpen ((specialise i).range : Set G) := by
    intro i
    rw [identifies i]
    have act : Continuous (fun g : G => g • point i) :=
      continuous_id.smul continuous_const
    exact (isOpen_discrete ({point i} : Set X)).preimage act
  have result := R12.specialised_comaps s hd D specialise (fun _ => f)
    (fun _ => hf) opened B hb
  simpa only [identifies] using result

#print axioms specialised_stabilizers
end Q473Plus.Audit.W06
