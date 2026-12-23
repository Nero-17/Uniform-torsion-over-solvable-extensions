import Mathlib

namespace Q473.Branch2952
open Set

/-- For a finite étale projection, openness comes from étaleness and
closedness from finiteness. The geometric fibre maps onto the topological
fibre and conjugate lifts have the same underlying point. -/
theorem noClopenSplit {X Y F G : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PreconnectedSpace X] [Group G] [MulAction G F]
    (p : Y → X) (ho : IsOpenMap p) (hc : IsClosedMap p)
    (x : X) (q : F → Y) (hq : ∀ y, p y = x → ∃ a, q a = y)
    (hinv : ∀ (g : G) (a : F), q (g • a) = q a)
    (htrans : ∀ a b : F, ∃ g : G, g • a = b)
    (U : Set Y) (hu : IsClopen U) (hne : U.Nonempty) : U = univ := by
  have lift (V : Set Y) (hv : IsClopen V) (hn : V.Nonempty) :
      ∃ a, q a ∈ V := by
    have him : IsClopen (p '' V) := ⟨hc V hv.isClosed, ho V hv.isOpen⟩
    have hx : x ∈ p '' V := by
      rw [him.eq_univ (hn.image p)]
      exact mem_univ x
    obtain ⟨y, hy, he⟩ := hx
    obtain ⟨a, rfl⟩ := hq y he
    exact ⟨a, hy⟩
  obtain ⟨a, ha⟩ := lift U hu hne
  apply Set.eq_univ_of_forall
  intro y
  by_contra hy
  obtain ⟨b, hb⟩ := lift Uᶜ hu.compl ⟨y, hy⟩
  obtain ⟨g, rfl⟩ := htrans a b
  rw [hinv] at hb
  exact hb ha

end Q473.Branch2952
