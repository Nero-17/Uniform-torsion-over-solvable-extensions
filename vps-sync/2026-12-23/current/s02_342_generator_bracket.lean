import Mathlib

open Filter Topology

theorem s02_342_generator_bracket
    {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [Group G]
    (H : Subgroup G) (log : G → V) (B : V →ₗ[K] V →ₗ[K] V)
    (T : G → V →ₗ[K] V) (a : ℕ → K)
    (closed : IsClosed (Submodule.span K (log '' (H : Set G)) : Set V))
    (conj : ∀ x ∈ H, ∀ y ∈ H, T x (log y) = log (x * y * x⁻¹))
    (series : ∀ x ∈ H, ∀ v ∈ Submodule.span K (log '' (H : Set G)),
      Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
        a i • ((fun w : V => T x w - w)^[i + 1]) v) atTop (𝓝 (B (log x) v))) :
    ∀ u ∈ Submodule.span K (log '' (H : Set G)),
      ∀ v ∈ Submodule.span K (log '' (H : Set G)), B u v ∈
        Submodule.span K (log '' (H : Set G)) := by
  let S := Submodule.span K (log '' (H : Set G))
  have stable (x : G) (hx : x ∈ H) : S ≤ S.comap (T x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    change T x (log y) ∈ S
    rw [conj x hx y hy]
    exact Submodule.subset_span ⟨_, H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx), rfl⟩
  intro u hu v hv
  have gen (x : G) (hx : x ∈ H) : B (log x) v ∈ S := by
    have iter (n : ℕ) : ((fun w : V => T x w - w)^[n]) v ∈ S := by
      induction n with
      | zero => exact hv
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact S.sub_mem (stable x hx ih) ih
    apply closed.mem_of_tendsto (series x hx v hv)
    exact Eventually.of_forall fun n => S.sum_mem fun i _ => S.smul_mem (a i) (iter (i + 1))
  have incl : S ≤ S.comap (B.flip v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact gen x hx
  exact incl hu
