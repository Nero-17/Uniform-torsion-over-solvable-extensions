import W06

namespace Q473Plus.Audit.Y06

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem orbit_quotient_stabilizers {r : ℕ} (s : Fin r → Γ)
    (hd : Dense (Subgroup.closure (Set.range s) : Set Γ))
    {P X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [ContinuousSMul G X]
    (D : P → Type*) [∀ i, Group (D i)]
    (specialise : ∀ i, D i →* G)
    (orbit : ∀ i, (G ⧸ (specialise i).range) ↪ X)
    (equivariant : ∀ i (g : G), orbit i (QuotientGroup.mk g) =
      g • orbit i (QuotientGroup.mk (1 : G)))
    (f : Γ →* G) (hf : Continuous f)
    (B : ℕ) (hb : ∀ i, (specialise i).range.index ≤ B) :
    (Set.range (fun i => (MulAction.stabilizer G
      (orbit i (QuotientGroup.mk (1 : G)))).comap f)).Finite ∧
    Nat.card (Set.range (fun i => (MulAction.stabilizer G
      (orbit i (QuotientGroup.mk (1 : G)))).comap f)) ≤
      ∑ j : Fin B, (j.val.succ.factorial)^r := by
  refine W06.specialised_stabilizers s hd D specialise
    (fun i => orbit i (QuotientGroup.mk (1 : G))) ?_ f hf B hb
  intro i
  ext g
  change g ∈ (specialise i).range ↔
    g • orbit i (QuotientGroup.mk (1 : G)) = orbit i (QuotientGroup.mk (1 : G))
  rw [← equivariant i g, (orbit i).injective.eq_iff, eq_comm, QuotientGroup.eq]
  simp

#print axioms orbit_quotient_stabilizers
end Q473Plus.Audit.Y06
