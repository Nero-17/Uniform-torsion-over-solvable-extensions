import Mathlib

namespace Q473.Logs2199

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (B : V →ₗ[R] V →ₗ[R] V) (ℓ : R)

def derived (L : Submodule R V) : Submodule R V :=
  Submodule.span R {z | ∃ x ∈ L, ∃ y ∈ L, B x y = z}

def Deep (L : Submodule R V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∃ z ∈ L, B x y = ℓ ^ 12 • z

theorem scaled {L : Submodule R V} (h : Deep B ℓ L)
    {u : V} (hu : u ∈ derived B L) : ∃ z ∈ L, u = ℓ ^ 12 • z := by
  unfold derived at hu
  refine Submodule.span_induction (p := fun v _ => ∃ z ∈ L, v = ℓ ^ 12 • z)
    ?_ ?_ ?_ ?_ hu
  · rintro v ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  · exact ⟨0, L.zero_mem, (smul_zero _).symm⟩
  · rintro u v _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, L.add_mem hx hy, (smul_add _ _ _).symm⟩
  · rintro a u _ ⟨x, hx, rfl⟩
    exact ⟨a • x, L.smul_mem a hx, smul_comm a (ℓ ^ 12) x⟩

theorem deepDerived {L : Submodule R V} (h : Deep B ℓ L) :
    Deep B ℓ (derived B L) := by
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := scaled B ℓ h hu
  obtain ⟨y, hy, rfl⟩ := scaled B ℓ h hv
  refine ⟨B (ℓ ^ 12 • x) y, ?_, map_smul _ _ _⟩
  unfold derived
  exact Submodule.subset_span ⟨_, L.smul_mem (ℓ ^ 12) hx, y, hy, rfl⟩

theorem iterate {G : Type*} [Group G] [TopologicalSpace G]
    (exp : V → G) (L : ℕ → Submodule R V) (U : ℕ → Subgroup G)
    (nextL : ∀ i, L (i+1) = derived B (L i))
    (deep : Deep B ℓ (L 0)) (base : ∀ x ∈ L 0, exp x ∈ U 0)
    (closed : ∀ i, IsClosed (U i : Set G))
    (corr : ∀ i, Deep B ℓ (L i) → (∀ x ∈ L i, exp x ∈ U i) →
      ∀ z ∈ derived B (L i), ∀ W ∈ nhds (exp z), ∃ g ∈ U (i+1), g ∈ W) :
    ∀ i, Deep B ℓ (L i) ∧ ∀ x ∈ L i, exp x ∈ U i := by
  intro i
  induction i with
  | zero => exact ⟨deep, base⟩
  | succ i ih =>
    rw [nextL i]
    refine ⟨deepDerived B ℓ ih.1, ?_⟩
    intro z hz
    apply (closed (i+1)).closure_subset
    apply mem_closure_iff.mpr
    intro W hW hzW
    obtain ⟨g, hg, hgW⟩ := corr i ih.1 ih.2 z hz W (hW.mem_nhds hzW)
    exact ⟨g, hgW, hg⟩

end Q473.Logs2199
