import CadBettiBoundedBlock
import CadWeightedCounts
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
theorem betti_weighted_actual_ranges [CompactSpace Γ]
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
    let Z := closure (point '' {x | Module.finrank K (E x) ≤ d ∧
      ¬ IsOpen ((τ x).range : Set Γ)})
    IsClosed Z ∧ Z ≠ univ ∧ Dense Zᶜ ∧
      ∃ b : ℕ, ∀ e ≤ d, ∀ T : Finset X,
        (∀ x ∈ T, Module.finrank K (E x) ≤ e ∧ point x ∉ Z) →
        (∀ x ∈ T, Finite (Γ ⧸ (τ x).range)) ∧
        (∑ x ∈ T, Nat.card (Γ ⧸ (τ x).range)) ≤ T.card * b ∧
        (∑ x ∈ T, Module.finrank K (E x) * Nat.card (Γ ⧸ (τ x).range)) ≤
          (∑ x ∈ T, Module.finrank K (E x)) * b ∧
        (∑ x ∈ T, Module.finrank K (E x)) * b ≤ T.card * e * b := by
  obtain ⟨R, U, _, fin, op, ne, spec⟩ :=
    betti_bounded_block_specializations (p := p) lang t ht B baseDegree rankBound
      point d E τ models
  apply open_cover_degree_weighted_counts point (fun x => (τ x).range)
    (fun x => Module.finrank K (E x)) d (fun _ : Unit => Set.univ)
    (fun _ => isOpen_univ) (fun _ => ⟨(), Set.mem_univ _⟩)
  · intro _
    exact ⟨R, fin, fun x hx => (spec x hx.1).1⟩
  · intro _
    refine ⟨U, op, ?_, fun x hx h => (spec x hx).2.1 h.2⟩
    rw [Set.univ_inter]
    exact fun x _ => (op.dense ne) x

end Q473Plus.Cad
