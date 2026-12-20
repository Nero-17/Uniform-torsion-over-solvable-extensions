import Mathlib

namespace Q473Plus.HilbertConeGraph

variable {K V W A B : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Add A] [Add B]

def cone (K : Type*) [Field K] [Module K V] (p : A → V) : Set (V × V × V) :=
  {t | ∃ x y : A, ∃ a b c : K, t = (a • p x, b • p y, c • p (x + y))}

theorem preserves_add (p : A → V) (q : B → W) (T : V ≃ₗ[K] W)
    (f : A → B)
    (points : ∀ x, ∃ a : K, a ≠ 0 ∧ T (p x) = a • q (f x))
    (separates : ∀ u v : B, ∀ a b : K, a ≠ 0 → a • q u = b • q v → u = v)
    (graph : (fun t : V × V × V => (T t.1, T t.2.1, T t.2.2)) ''
      cone K p = cone K q) (x y : A) : f (x + y) = f x + f y := by
  have h : (T (p x), T (p y), T (p (x + y))) ∈ cone K q := by
    rw [← graph]
    refine ⟨(p x, p y, p (x + y)), ?_, rfl⟩
    exact ⟨x, y, 1, 1, 1, by simp⟩
  obtain ⟨u, v, a, b, c, e⟩ := h
  obtain ⟨ex, ey, ez⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  obtain ⟨i, hi, ei⟩ := points x
  obtain ⟨j, hj, ej⟩ := points y
  obtain ⟨k, hk, ek⟩ := points (x + y)
  exact (separates _ _ k c hk (ek.symm.trans ez)).trans
    (congrArg₂ (· + ·) (separates _ _ i a hi (ei.symm.trans ex)).symm
      (separates _ _ j b hj (ej.symm.trans ey)).symm)

end Q473Plus.HilbertConeGraph
