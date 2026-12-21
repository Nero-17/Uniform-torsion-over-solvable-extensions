import Q473Plus.Cad.ConfigurationClasses
import Q473Plus.ActualSpecializations

open Set TopologicalSpace
namespace Q473Plus.Cad

/-- A dense collection of non-open specializations forces a single
conjugacy class of non-open specializations to be dense. -/
theorem proper_bad_closure_of_classes {X S Γ : Type*}
    [TopologicalSpace S] [IrreducibleSpace S] [Group Γ] [TopologicalSpace Γ]
    (pt : X → S) (L : X → Subgroup Γ) (Y : Set X)
    (classes : FiniteClasses L Y)
    (avoid : ∀ H : Subgroup Γ, ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ Y, pt x ∈ U → (∃ a : Γ, L x = H.map (MulAut.conj a).toMonoidHom) →
        IsOpen (L x : Set Γ)) :
    ∃ Z : Set S, IsClosed Z ∧ Z ≠ univ ∧
      ∀ x ∈ Y, pt x ∉ Z → IsOpen (L x : Set Γ) := by
  classical
  obtain ⟨R, fin, reps⟩ := classes
  have patch : ∀ T : Set (Subgroup Γ), T.Finite →
      ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧
        ∀ x ∈ Y, pt x ∈ U → ∀ H ∈ T, (∃ a : Γ, L x = H.map (MulAut.conj a).toMonoidHom) →
          IsOpen (L x : Set Γ) := by
    intro T ht
    induction T, ht using Set.Finite.induction_on with
    | empty => exact ⟨univ, isOpen_univ, Set.univ_nonempty, fun _ _ _ _ h => (Set.notMem_empty _ h).elim⟩
    | @insert H T _ _ ih =>
      obtain ⟨U, hu, nu, good⟩ := ih
      obtain ⟨V, hv, nv, one⟩ := avoid H
      refine ⟨U ∩ V, hu.inter hv, ?_, ?_⟩
      · have meet := PreirreducibleSpace.isPreirreducible_univ U V hu hv (by simpa using nu) (by simpa using nv)
        simpa [Set.inter_assoc] using meet
      · rintro x hx ⟨xu,xv⟩ K hK e
        rcases Set.mem_insert_iff.mp hK with rfl | hK
        · exact one x hx xv e
        · exact good x hx xu K hK e
  obtain ⟨U, hu, ⟨u, hu'⟩, good⟩ := patch R fin
  refine ⟨Uᶜ, hu.isClosed_compl, ?_, ?_⟩
  · intro eq
    exact (show u ∈ Uᶜ by rw [eq]; trivial) hu'
  · intro x hx out
    obtain ⟨H, hH, e⟩ := reps x hx
    exact good x hx (not_not.mp out) H hH e

end Q473Plus.Cad

open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  {C X G Γ ι : Type} [TopologicalSpace C] [NoetherianSpace C]
  [Group G] [Group Γ] [_root_.Finite ι] [MulAction G ι]

theorem configuration_bad_proper (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I]
    (cfg : X → C) (A : StalkAction G Γ ι)
    (E : X → IntermediateField F Ω) (σ : X → (Ω ≃ₐ[F] Ω) →* G)
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (e : ∀ x, (E x →ₐ[F] Ω) ≃ ι)
    (equivariance : ∀ x, ∀ g : Ω ≃ₐ[F] Ω,
      e x (g.toAlgHom.comp (E x).val) = σ x g • e x (E x).val)
    (comparison : ∀ x, ∀ g : Ω ≃ₐ[E x] Ω,
      A.act (σ x (g.restrictScalars F)) (e x (E x).val) = τ x g)
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (charts : HasCharts p I cfg (fun x => (σ x).range) t K)
    {S : Type} [TopologicalSpace S] [IrreducibleSpace S] [TopologicalSpace Γ]
    (pt : X → S)
    (avoid : ∀ H : Subgroup Γ, ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ (univ : Set X), pt x ∈ U →
        (∃ a : Γ, (τ x).range = H.map (MulAut.conj a).toMonoidHom) →
        IsOpen ((τ x).range : Set Γ)) :
    ∃ Z : Set S, IsClosed Z ∧ Z ≠ univ ∧
      ∀ x ∈ (univ : Set X), pt x ∉ Z → IsOpen ((τ x).range : Set Γ) := by
  exact proper_bad_closure_of_classes pt (fun x => (τ x).range) univ
    (configuration_classes p I cfg A E σ τ e equivariance comparison lang t ht K charts) avoid

end Q473Plus.Cad
