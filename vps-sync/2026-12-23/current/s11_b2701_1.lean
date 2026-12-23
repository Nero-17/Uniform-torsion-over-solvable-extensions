import Mathlib

namespace Q473.CE74.Period2701

/-- The simple ideals form a discrete family. -/
theorem fixedIdeal {G I V : Type*} [TopologicalSpace G] [PreconnectedSpace G]
    [TopologicalSpace I] [DiscreteTopology I] (e : G) (i : I)
    (orbit : G → I) (hc : Continuous orbit) (he : orbit e = i)
    (ideal : I → Set V) (act : G → V → V)
    (perm : ∀ g, act g '' ideal i = ideal (orbit g)) (g : G) :
    act g '' ideal i = ideal i := by
  have h : IsClopen (orbit ⁻¹' {i}) :=
    by constructor <;> first | exact isClosed_singleton.preimage hc | exact (isOpen_discrete _).preimage hc
  have eq : orbit g = i := by
    change g ∈ orbit ⁻¹' ({i} : Set I)
    rcases isClopen_iff.mp h with h0 | h1
    · have mem : e ∈ orbit ⁻¹' ({i} : Set I) := he
      rw [h0] at mem
      exact False.elim mem
    · rw [h1]
      exact Set.mem_univ _
  rw [perm, eq]

/-- Apply to parallel transport and to the generic Hodge action.
B is the polarisation orthogonal complement of A. -/
theorem projectorCommutes {V : Type*} [AddCommGroup V]
    (A B : Set V) (p T : V →+ V)
    (split : ∀ v, p v ∈ A ∧ v - p v ∈ B)
    (onA : ∀ a ∈ A, p a = a) (onB : ∀ b ∈ B, p b = 0)
    (ha : Set.MapsTo T A A) (hb : Set.MapsTo T B B) (v : V) :
    p (T v) = T (p v) := by
  have h := onB _ (hb (split v).2)
  rw [map_sub, map_sub, onA _ (ha (split v).1)] at h
  exact sub_eq_zero.mp h

/-- In flat coordinates the projector is constant. The simultaneous
commutation locus is closed by continuity of the Hodge operators. -/
theorem extendProjector {X V K : Type*} [TopologicalSpace X]
    [TopologicalSpace V] [T2Space V] (D : Set X) (hd : Dense D)
    (p : V → V) (hp : Continuous p) (H : X → K → V → V)
    (hc : ∀ k v, Continuous fun x => H x k v)
    (generic : ∀ x ∈ D, ∀ k v, p (H x k v) = H x k (p v))
    (x : X) (k : K) (v : V) : p (H x k v) = H x k (p v) := by
  have closed : IsClosed {y | p (H y k v) = H y k (p v)} :=
    isClosed_eq (hp.comp (hc k v)) (hc k (p v))
  exact closure_minimal (fun y hy => generic y hy k v) closed (hd x)

end Q473.CE74.Period2701
