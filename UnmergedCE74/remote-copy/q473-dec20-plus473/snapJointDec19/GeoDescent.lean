import Mathlib.Topology.Connected.Basic

namespace Q473Plus.Cad

/-- A locally constant lifted filtration on each connected fibre descends
uniquely. Any local section computes the descended map on its domain. -/
theorem geo53_filtration_descent {S V F : Type*} [TopologicalSpace S]
    (p : S → V) (onto : Function.Surjective p) (f : S → F)
    (conn : ∀ v, IsPreconnected {x | p x = v})
    (loc : ∀ v a, IsOpen {x | p x = v → f x = a} ∧
      IsOpen {x | p x = v → f x ≠ a}) :
    ∃! g : V → F, (∀ x, g (p x) = f x) ∧
      ∀ (U : Set V) (s : U → S), (∀ u, p (s u) = u.val) →
        ∀ u, g u.val = f (s u) := by
  classical
  choose r hr using onto
  have eq (x : S) : f (r (p x)) = f x := by
    by_contra bad
    obtain ⟨z, hz, h₁, h₂⟩ := conn (p x)
      {y | p y = p x → f y = f x} {y | p y = p x → f y ≠ f x}
      (loc (p x) (f x)).1 (loc (p x) (f x)).2
      (fun y _ => (eq_or_ne (f y) (f x)).imp (fun h _ => h) (fun h _ => h))
      ⟨x, rfl, fun _ => rfl⟩ ⟨r (p x), hr _, fun _ => bad⟩
    exact h₂ hz (h₁ hz)
  refine ⟨fun v => f (r v), ⟨eq, ?_⟩, ?_⟩
  · intro U s hs u
    simpa only [hs u] using eq (s u)
  · intro g hg
    funext v
    simpa only [hr v] using hg.1 (r v)

end Q473Plus.Cad
