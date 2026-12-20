import TowerCad20Lift

namespace Q473Plus.Cad
open Filter Topology

theorem rational_tower_limit
    {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [CompactSpace S] [FirstCountableTopology S]
    (Z : ℕ → Set X)
    (enum : ∀ C : Set X, IsClosed C → C ≠ Set.univ → ∃ i, C ⊆ Z i)
    (image : X → S) (finiteIndex : S → ℕ → Prop)
    (unbounded : ∀ n : ℕ, ∃ x, (∀ i ≤ n, x ∉ Z i) ∧
      ∀ b ≤ n, ¬ finiteIndex (image x) b)
    (isolated : ∀ H b, finiteIndex H b → IsOpen ({H} : Set S))
    (surj : ℕ → Set S) (closed : ∀ j, IsClosed (surj j))
    (sectionSurj : ∀ x j, image x ∈ surj j)
    (neighborhood : S → ℕ → Set S)
    (basis : ∀ H j, neighborhood H j ∈ 𝓝 H) :
    ∃ H, (∀ b, ¬ finiteIndex H b) ∧ (∀ j, H ∈ surj j) ∧
      ∀ j, Dense {x | image x ∈ neighborhood H j} := by
  choose x hx using unbounded
  obtain ⟨H, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun n => image (x n))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro b hb
    have he := ht.eventually ((isolated H b hb).eventually_mem (Set.mem_singleton H))
    obtain ⟨n, hn, hbn⟩ := (he.and (eventually_ge_atTop b)).exists
    have eq : image (x (φ n)) = H := hn
    exact (hx (φ n)).2 b (hbn.trans (hφ.id_le n)) (eq.symm ▸ hb)
  · intro j
    exact (closed j).mem_of_tendsto ht (Eventually.of_forall fun n => sectionSurj _ j)
  · intro j
    rw [dense_iff_closure_eq]
    by_contra hn
    obtain ⟨i, hi⟩ := enum _ isClosed_closure hn
    obtain ⟨n, hmem, hin⟩ :=
      ((ht.eventually (basis H j)).and (eventually_ge_atTop i)).exists
    exact (hx (φ n)).1 i (hin.trans (hφ.id_le n))
      (hi (subset_closure (show x (φ n) ∈ {x | image x ∈ neighborhood H j} from hmem)))

theorem rational_tower_lifts
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X)
    (hf : ∀ C : Set Y, IsClosed C → C ≠ Set.univ →
      IsClosed (f '' C) ∧ f '' C ≠ Set.univ)
    (A : Set X) (ha : Dense A) (s : Set Y)
    (lift : ∀ x ∈ A, ∃ y ∈ s, f y = x) : Dense s := by
  rw [dense_iff_closure_eq]
  by_contra hn
  obtain ⟨hc, hp⟩ := hf (closure s) isClosed_closure hn
  apply hp
  apply Set.eq_univ_of_forall
  intro x
  refine closure_minimal ?_ hc (ha x)
  intro z hz
  obtain ⟨y, hy, he⟩ := lift z hz
  exact ⟨y, subset_closure hy, he⟩

end Q473Plus.Cad
