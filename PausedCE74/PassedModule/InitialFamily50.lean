import DerivedInitial24
import DerivedFamily24

namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]

theorem initial_family50 (D : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (X : Matrix (Fin d) (Fin d) ℤ_[p])
    (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
    (hr : Tendsto r atTop atTop)
    (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (mem : ∀ m, u m ∈ D)
    (hu : ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m)) :
    normalizedFamily24 D X := by
  obtain ⟨hA,hval⟩ := derived_initial_limits24 X Z r hr u hu
  have hinv := derived_initial_inverse24 (fun m => X + (p : ℤ_[p]) ^ m • Z m) r hr u hu
  refine ⟨u, _, r, mem, hu, ?_, hA⟩
  apply Units.isEmbedding_embedProduct.toIsInducing.tendsto_nhds_iff.mpr
  exact hval.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp hinv)

theorem initial_derived_zero50
    (D : ℕ → Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (step : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ).topologicalClosure)
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (start : ∀ X ∈ L, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ D 0) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (h : ℕ) (deep : ∀ X ∈ L, ∃ m : ℕ,
      (p : ℤ_[p]) ^ m • X ∈ Submodule.span ℤ_[p] (bracketWords24 L h))
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (x : Fin d → ℤ_[p]) (fixed : ∀ u ∈ D h, u.val *ᵥ x = x) : x = 0 := by
  refine derived_span_zero24 (D h) (bracketWords24 L h) L
    (derived_family24 D step L ?_ h) deep none x fixed
  intro X hX
  obtain ⟨Z,r,u,hr,mem,hu⟩ := start X hX
  exact initial_family50 (D 0) X Z r hr u mem hu

end Q473Plus.Lie.Grid.Model

