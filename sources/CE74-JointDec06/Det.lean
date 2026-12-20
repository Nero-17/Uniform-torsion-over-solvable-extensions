import Q473Plus.Lie.GramIndex

namespace Q473Plus.Lie.Nearby
open Matrix

theorem gram_lattice_sandwich {I V E : Type} [Fintype I] [DecidableEq I]
    [CommRing V] [AddCommGroup E] [Module V E]
    (T M G : Matrix I I V) (p : V) (a : ℕ)
    (gram : G = Tᵀ * M * T) (hd : G.det ∣ p ^ a)
    (L : Submodule V E) (act : (I → V) →ₗ[V] Module.End V E)
    (unit : ∃ v, act v = LinearMap.id)
    (stable : ∀ w, ∀ x ∈ L, act (T *ᵥ w) x ∈ L) :
    T.det ^ 2 ∣ p ^ a ∧
    L ≤ Submodule.span V {y | ∃ v, ∃ x ∈ L, act v x = y} ∧
    ∀ y ∈ Submodule.span V {z | ∃ v, ∃ x ∈ L, act v x = z}, T.det • y ∈ L := by
  obtain ⟨dvd, clear⟩ := gram_index T M G p a gram hd
  refine ⟨dvd, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := unit
    intro x hx
    exact Submodule.subset_span ⟨v, x, hx, by rw [hv]; rfl⟩
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, x, hx, rfl⟩ := hz
      obtain ⟨w, hw⟩ := clear v
      simpa only [hw, map_smul, LinearMap.smul_apply] using stable w x hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact L.add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact L.smul_mem c hx

end Q473Plus.Lie.Nearby
