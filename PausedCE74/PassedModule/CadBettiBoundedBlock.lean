import CadChartedBoundedBlock
import Q473Plus.Cad.BettiCharts
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition

namespace Q473Plus.Cad

open Set

variable {K L Γ S X : Type} [Field K] [Field L] [Algebra K L]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    [TopologicalSpace S] [IrreducibleSpace S]

/-- A configuration group and a block projection may be chosen separately
for each positive residue degree. Only the target group is common. -/
theorem betti_bounded_block_specializations
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {p : ℕ} [Fact p.Prime] (lang : Uniform) (t : Set k)
    (ht : AlgebraicIndepOn ℚ id t)
    (B : IntermediateField (IntermediateField.adjoin ℚ t) k)
    [IsGalois B k] (baseDegree : ℕ) (rankBound : Module.rank (IntermediateField.adjoin ℚ t) B ≤ baseDegree)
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
          BettiCharts p I cfg (fun x => (σ x).range) t B) ∧
        ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧ ∀ x : Y, point x.val ∈ U →
          IsClosed ((σ x).range : Set G) ∧ (σ x).range.FiniteIndex ∧
          Function.Surjective (A.onBlock (e x (E x.val).val))) :
    ∃ (T : Set (Subgroup Γ)) (U : Set S) (b : ℕ), T.Finite ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ x, Module.finrank K (E x) ≤ d →
        (∃ H ∈ T, ∃ a : Γ, (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
        (point x ∈ U → IsOpen ((τ x).range : Set Γ)) ∧
        (IsOpen ((τ x).range : Set Γ) → (τ x).range.index ≤ b) := by
  apply charted_bounded_block_specializations (p := p) lang t ht B point d E τ
  intro m hm md
  obtain ⟨G, gg, tg, cg, act, A, σ, e, topology, equiv, comp,
    ⟨I,C,dec,ftI,tc,nc,cfg,charts⟩,good⟩ := models m hm md
  exact ⟨G, gg, tg, cg, act, A, σ, e, topology, equiv, comp,
    ⟨I,C,dec,ftI,tc,nc,cfg,charts.toTower.toCharts baseDegree rankBound⟩,good⟩

end Q473Plus.Cad
