import CadBlockAmbient
import Q473Plus.Cad.BoundedDegree
import Q473Plus.Cad.ConfigurationClasses
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition

namespace Q473Plus.Cad

open Set

variable {K L Γ S X : Type} [Field K] [Field L] [Algebra K L]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    [TopologicalSpace S] [IrreducibleSpace S]

/-- A configuration group and a block projection may be chosen separately
for each positive residue degree. Only the target group is common. -/
theorem charted_bounded_block_specializations
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {p : ℕ} [Fact p.Prime] (lang : Uniform) (t : Set k)
    (ht : AlgebraicIndepOn ℚ id t)
    (B : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (point : X → S) (d : ℕ)
    (E : X → IntermediateField K L) [∀ x, FiniteDimensional K (E x)]
    (τ : ∀ x, (L ≃ₐ[E x] L) →* Γ)
    (models : ∀ m : ℕ, 0 < m → m ≤ d →
      let Y := {x : X // Module.finrank K (E x) = m}
      ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : CompactSpace G)
        (_ : MulAction G (Fin m)) (A : StalkAction G Γ (Fin m))
        (σ : Y → (L ≃ₐ[K] L) →* G) (e : ∀ x : Y, (E x.val →ₐ[K] L) ≃ Fin m),
        ‹TopologicalSpace G› = TopologicalSpace.induced A.configCoordinates inferInstance ∧
        (∀ x, ∀ g : L ≃ₐ[K] L,
          e x (g.toAlgHom.comp (E x.val).val) = σ x g • e x (E x.val).val) ∧
        (∀ x, ∀ g : L ≃ₐ[E x.val] L,
          A.act (σ x (g.restrictScalars K)) (e x (E x.val).val) = τ x.val g) ∧
        (∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
          (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C) (cfg : Y → C),
          HasCharts p I cfg (fun x => (σ x).range) t B) ∧
        ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧ ∀ x : Y, point x.val ∈ U →
          IsClosed ((σ x).range : Set G) ∧ (σ x).range.FiniteIndex ∧
          Function.Surjective (A.onBlock (e x (E x.val).val))) :
    ∃ (T : Set (Subgroup Γ)) (U : Set S) (b : ℕ), T.Finite ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ x, Module.finrank K (E x) ≤ d →
        (∃ H ∈ T, ∃ a : Γ, (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
        (point x ∈ U → IsOpen ((τ x).range : Set Γ)) ∧
        (IsOpen ((τ x).range : Set Γ) → (τ x).range.index ≤ b) := by
  have fixed := bounded_degree_images (fun x => Module.finrank K (E x))
    (fun x => Module.finrank_pos) point (fun x => (τ x).range) d
  suffices step : ∃ T : Set (Subgroup Γ), T.Finite ∧
      (∀ x, Module.finrank K (E x) ≤ d → ∃ H ∈ T, ∃ a : Γ,
        (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧
        ∀ x, Module.finrank K (E x) ≤ d → point x ∈ U → IsOpen ((τ x).range : Set Γ) by
    obtain ⟨T, fin, rep, U, op, ne, good⟩ := step
    obtain ⟨b, bound⟩ := conjugacy_index_bound (fun x => (τ x).range)
      (fun x => Module.finrank K (E x) ≤ d) T fin rep
    exact ⟨T, U, b, fin, op, ne, fun x hx => ⟨rep x hx, good x hx, bound x hx⟩⟩
  apply fixed
  intro m hm md
  obtain ⟨G, gg, tg, cg, act, A, σ, e, topology, equiv, comp, ⟨I,C,dec,ftI,tc,nc,cfg,charts⟩,
    U, op, ne, good⟩ := models m hm md
  obtain ⟨R, fin, rep⟩ := chart_classes p I cfg (fun x => (σ x).range) lang t ht B charts
  obtain ⟨T, ft, cover⟩ := A.specialization_classes
    (fun x : {x : X // Module.finrank K (E x) = m} => E x.val)
    σ (fun x => τ x.val) e equiv comp R fin (fun x => rep x (Set.mem_univ x))
  refine ⟨T, ft, fun x hx => cover ⟨x,hx⟩, U, op, ne, ?_⟩
  intro x hx hp
  let y : {x : X // Module.finrank K (E x) = m} := ⟨x,hx⟩
  obtain ⟨closed, fi, sur⟩ := good y hp
  letI : (σ y).range.FiniteIndex := fi
  exact (A.full_block_specialization_bound topology (E x) (σ y) (τ x) (e y)
    (equiv y) (comp y) closed sur).1

end Q473Plus.Cad
