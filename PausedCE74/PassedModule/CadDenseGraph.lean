import Q473Plus.Effect.GenericCoordinates
import Mathlib.Topology.ClusterPt

namespace Q473Plus.Effect

variable {K S Ω J X : Type} [Field K] [Field S] [Algebra K S]
  [Field Ω] [Algebra K Ω] [TopologicalSpace X]

theorem dense_bad_chart_test (bad U : Set X) (hd : Dense bad) (ho : IsOpen U)
    (f : X → Ω) (op : IsOpen {x | f x ≠ 0})
    (w : ∃ x ∈ U, f x ≠ 0) :
    ∃ x ∈ bad, x ∈ U ∧ f x ≠ 0 := by
  obtain ⟨x,hx,hf⟩ := w
  obtain ⟨y,hy,hb⟩ := mem_closure_iff.mp (hd x) _ (ho.inter op) ⟨hx,hf⟩
  exact ⟨y,hb,hy.1,hy.2⟩

theorem dense_bad_graph_separates
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (i : X → J) (ev : ∀ x, A (i x) →ₐ[K] Ω) (d : ℤ × ℤ)
    (bad U : Set X) (hd : Dense bad) (ho : IsOpen U)
    (op : ∀ u ∈ graphSpace A h t i ev d, IsOpen {x | u.2 x ≠ 0})
    (detect : ∀ u ∈ graphSpace A h t i ev d, u.1 ≠ 0 → ∃ x ∈ U, u.2 x ≠ 0)
    (u v : S × (X → Ω)) (hu : u ∈ graphSpace A h t i ev d)
    (hv : v ∈ graphSpace A h t i ev d)
    (eq : ∀ x ∈ bad, x ∈ U → u.2 x = v.2 x) : u = v := by
  apply graph_injective A h t i ev d hu hv
  change u.1 = v.1
  by_contra hn
  have mem := (graphSpace A h t i ev d).sub_mem hu hv
  have nz : (u - v).1 ≠ 0 := sub_ne_zero.mpr hn
  obtain ⟨x,hb,hx,ne⟩ := dense_bad_chart_test bad U hd ho (u-v).2
    (op _ mem) (detect _ mem nz)
  exact ne (sub_eq_zero.mpr (eq x hb hx))

end Q473Plus.Effect
