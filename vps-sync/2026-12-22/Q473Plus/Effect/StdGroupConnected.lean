import Q473Plus.Effect.StdGroupData
namespace Q473Plus.Effect.Atlas.Query

theorem std_group_connected {A X : Type} [AddCommGroup A] [TopologicalSpace X] [Nonempty X]
    [AddCommGroup (ConnectedComponents X)] [Fintype (ConnectedComponents X)]
    (p : A →+ ConnectedComponents X) (onto : Function.Surjective p)
    (D : ℕ) (degree : ConnectedComponents X → ℕ) (positive : ∀ b, 0 < degree b)
    (total : ∑ b, degree b ≤ D)
    (divisible : ConnectedSpace X → ∀ n : ℕ, 0 < n →
      Function.Surjective fun a : A => n • a) :
    (∀ i : Fin D, Function.Surjective fun a : A => (i.val+1) • a) ↔ ConnectedSpace X := by
  have conn : Subsingleton (ConnectedComponents X) ↔ ConnectedSpace X := by
    constructor
    · intro h
      have pre : PreconnectedSpace X := by
        apply preconnectedSpace_iff_connectedComponent.mpr
        intro x
        apply Set.eq_univ_of_forall
        intro y
        have eq := ConnectedComponents.coe_eq_coe.mp
          (h.elim (ConnectedComponents.mk x) (ConnectedComponents.mk y))
        rw [eq]
        exact mem_connectedComponent
      exact { toPreconnectedSpace := pre, toNonempty := inferInstance }
    · intro h
      infer_instance
  have bound : Nat.card (ConnectedComponents X) ≤ D := by
    calc
      Nat.card (ConnectedComponents X) = ∑ _b : ConnectedComponents X, 1 := by simp [Nat.card_eq_fintype_card]
      _ ≤ ∑ b, degree b := Finset.sum_le_sum fun i _ => positive i
      _ ≤ D := total
  exact (groupData_components D p onto bound (fun h => divisible (conn.mp h))).trans conn
end Q473Plus.Effect.Atlas.Query


