import HilbertFrameTransport

namespace Q473Plus.HilbertConeGraph

inductive Label (M : Type) where
  | carrier
  | add
  | mark (i : M)

def slots {M : Type} : Label M → Type
  | .carrier => Fin 1
  | .add => Fin 3
  | .mark _ => Fin 1

def family {M A V : Type} (K : Type) [Field K] [AddCommGroup V] [Module K V]
    [Add A] (p : A → V) (m : M → A) : ∀ i : Label M, Set (slots i → V)
  | .carrier => {x : Fin 1 → V | ∃ a : A, ∃ c : K, x 0 = c • p a}
  | .add => {x : Fin 3 → V | ∃ a b : A, ∃ c d e : K,
      (x 0, x 1, x 2) = (c • p a, d • p b, e • p (a + b))}
  | .mark i => {x : Fin 1 → V | ∃ c : K, x 0 = c • p (m i)}

end Q473Plus.HilbertConeGraph
