import HilbertConeGraph

namespace Q473Plus.HilbertConeGraph

variable {K : Type} {V W A B : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Add A] [Add B]

def triples (K : Type) [Field K] [Module K V] (p : A → V) : Set (Fin 3 → V) :=
  {x | (x 0, x 1, x 2) ∈ cone K p}

theorem triple_push (p : A → V) (q : B → W) (T : V ≃ₗ[K] W)
    (h : (fun x : Fin 3 → V => T ∘ x) '' triples K p = triples K q) :
    (fun t : V × V × V => (T t.1, T t.2.1, T t.2.2)) '' cone K p = cone K q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, b, c⟩, ha, rfl⟩
    have hm : T ∘ ![a, b, c] ∈ triples K q := by
      rw [← h]
      exact ⟨![a, b, c], ha, rfl⟩
    exact hm
  · rintro ⟨a, b, c⟩ ha
    have hm : ![a, b, c] ∈ triples K q := ha
    rw [← h] at hm
    obtain ⟨x, hx, e⟩ := hm
    exact ⟨(x 0, x 1, x 2), hx,
      congrArg (fun y : Fin 3 → W => (y 0, y 1, y 2)) e⟩

end Q473Plus.HilbertConeGraph
