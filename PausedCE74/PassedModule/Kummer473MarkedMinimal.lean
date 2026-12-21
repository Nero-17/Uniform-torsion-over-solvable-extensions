import Kummer473MarkedClosed

namespace Q473.Kummer473

theorem markedLocalMinimal473 {X ι : Type} [TopologicalSpace X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsClosed (C i))
    (hcov : ∀ x, ∃ i, x ∈ C i)
    (R : X → Type) [∀ x, CommRing (R x)]
    (a : ∀ x, R x)
    (P : ∀ x, {i // x ∈ C i} → Ideal (R x))
    (hinj : ∀ x, Function.Injective (P x))
    (hmin : ∀ x i, (P x i).IsPrime ∧ a x ∈ P x i ∧
      ∀ J : Ideal (R x), J.IsPrime → a x ∈ J → J ≤ P x i → P x i ≤ J)
    (hu : ∀ x, ∃! Q : Ideal (R x), Q.IsPrime ∧ a x ∈ Q ∧
      ∀ J : Ideal (R x), J.IsPrime → a x ∈ J → J ≤ Q → Q ≤ J)
    (p : ι → Prop) :
    IsClopen (⋃ i : {i // p i}, C i.val) := by
  refine markedClosedBranches473 C hc hcov ?_ p
  intro x i j hi hj
  exact congrArg Subtype.val (hinj x
    ((hu x).unique (hmin x ⟨i, hi⟩) (hmin x ⟨j, hj⟩)))

end Q473.Kummer473
