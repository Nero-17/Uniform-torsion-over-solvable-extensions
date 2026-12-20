import HilbertConeFamily

namespace Q473Plus.HilbertConeGraph
open Q473Plus.Effect.Payload

theorem family_push (K : Type) [Field K] {A V W M : Type} [Add A]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (p : A → V) (m : M → A) (T : V →ₗ[K] W) :
    hilbertPush (fun v => T v) (family K p m) = family K (fun a => T (p a)) m := by
  funext i
  cases i with
  | carrier =>
    change (fun x : Fin 1 → V => T ∘ x) '' {x | ∃ a : A, ∃ c : K, x 0 = c • p a} =
      {x | ∃ a : A, ∃ c : K, x 0 = c • T (p a)}
    ext y
    constructor
    · rintro ⟨x, ⟨a,c,h⟩, rfl⟩
      exact ⟨a,c,by simp [h]⟩
    · rintro ⟨a,c,h⟩
      refine ⟨fun _ => c • p a, ⟨a,c,rfl⟩, ?_⟩
      funext j
      fin_cases j
      simpa using h.symm
  | add =>
    change (fun x : Fin 3 → V => T ∘ x) '' {x | ∃ a b : A, ∃ c d e : K,
      (x 0, x 1, x 2) = (c • p a, d • p b, e • p (a + b))} =
      {x | ∃ a b : A, ∃ c d e : K,
      (x 0, x 1, x 2) = (c • T (p a), d • T (p b), e • T (p (a + b)))}
    ext y
    constructor
    · rintro ⟨x, ⟨a,b,c,d,e,h⟩, rfl⟩
      simp only [Prod.mk.injEq] at h
      exact ⟨a,b,c,d,e,by simp [h.1,h.2.1,h.2.2]⟩
    · rintro ⟨a,b,c,d,e,h⟩
      simp only [Prod.mk.injEq] at h
      refine ⟨![c • p a, d • p b, e • p (a + b)], ⟨a,b,c,d,e,rfl⟩, ?_⟩
      funext j
      fin_cases j <;> simp [h.1,h.2.1,h.2.2]
  | mark i =>
    change (fun x : Fin 1 → V => T ∘ x) '' {x | ∃ c : K, x 0 = c • p (m i)} =
      {x | ∃ c : K, x 0 = c • T (p (m i))}
    ext y
    constructor
    · rintro ⟨x, ⟨c,h⟩, rfl⟩
      exact ⟨c,by simp [h]⟩
    · rintro ⟨c,h⟩
      refine ⟨fun _ => c • p (m i), ⟨c,rfl⟩, ?_⟩
      funext j
      fin_cases j
      simpa using h.symm

end Q473Plus.HilbertConeGraph
