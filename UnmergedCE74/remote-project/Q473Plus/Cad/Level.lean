import Q473Plus.Cad.MatrixIsolation
import Q473Plus.Cad.FiniteTargets
import Q473Plus.Effect.MIT04

open Topology NormedSpace Set
open UniformBombieriLang.BirationalTypes

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K : ℕ → Type*} [∀ j, Group (K j)] [∀ j, Finite (K j)]

/-- Function-field formulation. In the common geometric tower field,
the target fields descend to the indicated covers by pointwise invariance.
Only the individual infinite-index towers enter the geometric hypothesis. -/
theorem level_intro {k E : Type} [Field k] [Field E] [Algebra k E]
    (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hs : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (hp : ∀ i, 0 < i → ∀ j, IsPGroup p ((π j).comp (π i).ker.subtype).range)
    (σ : G →* (E ≃ₐ[k] E))
    (tower : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      ∃ j, ∃ W : IntermediateField k E, W ≠ ⊥ ∧ GeneralType k W ∧
        ∀ g : G, π j g ∈ H.map (π j) → ∀ x ∈ W, σ g x = x) :
    ∃ C : ℕ, ∃ targets : Set (IntermediateField k E), targets.Finite ∧
      (∀ W ∈ targets, W ≠ ⊥ ∧ GeneralType k W) ∧
      ∀ J : Subgroup G, IsOpen (J : Set G) → C < J.index →
        ∃ W ∈ targets, ∀ g ∈ J, ∀ x ∈ W, σ g x = x := by
  classical
  let good : ∀ j, Subgroup (K j) → Prop := fun j U =>
    ∃ W : IntermediateField k E, W ≠ ⊥ ∧ GeneralType k W ∧
      ∀ g : G, π j g ∈ U → ∀ x ∈ W, σ g x = x
  obtain ⟨C, hC⟩ := bounded_target_levels π hf good
    (matrix_isolation hr ρ he π hm hf hs hp) tower
  letI : ∀ j, Finite (Subgroup (K j)) := fun j =>
    Finite.of_injective (fun U : Subgroup (K j) => (U : Set (K j))) SetLike.coe_injective
  let I := Σ j : Fin (C + 1), {U : Subgroup (K j.val) // good j.val U}
  let target : I → IntermediateField k E := fun i => Classical.choose i.2.property
  refine ⟨C, Set.range target, Set.finite_range target, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(Classical.choose_spec i.2.property).1, (Classical.choose_spec i.2.property).2.1⟩
  · intro J ho hi
    obtain ⟨j, hj, hgood⟩ := hC J (J.isClosed_of_isOpen ho) hi
    let i : I := ⟨⟨j, Nat.lt_succ_of_le hj⟩, ⟨J.map (π j), hgood⟩⟩
    refine ⟨target i, ⟨i, rfl⟩, ?_⟩
    intro g hg
    exact (Classical.choose_spec hgood).2.2 g (Subgroup.mem_map_of_mem (π j) hg)

end Q473Plus.Cad

