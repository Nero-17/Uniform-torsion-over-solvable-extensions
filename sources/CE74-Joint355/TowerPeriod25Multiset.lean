import TowerPeriod25KS

namespace Q473Plus.Cad

variable {R : Type*} [CommRing R] {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Module R V] {I X : Type*}

theorem ks_multiplicities_mem_powerset
    {summand complement ambient : Multiset I}
    (h : summand + complement = ambient) :
    summand ∈ ambient.powerset := by
  subst ambient
  exact Multiset.mem_powerset.mpr (le_self_add)

theorem ks_summand_finite_candidates
    (ambient : Multiset I) (summand complement : X → Multiset I)
    (h : ∀ x, summand x + complement x = ambient) :
    (Set.range summand).Finite := by
  classical
  apply ambient.powerset.toFinset.finite_toSet.subset
  rintro _ ⟨x, rfl⟩
  exact Multiset.mem_toFinset.mpr (ks_multiplicities_mem_powerset (h x))

variable (ambient : Multiset I)
    (model : Multiset I → Type*) [∀ m, AddCommGroup (model m)]
    [∀ m, Module R (model m)]
    (action : ∀ m, G →* (model m ≃ₗ[R] model m))
    (ρ : X → G →* (V ≃ₗ[R] V))

/-- The decomposition of V and that of its complement are taken from
the same splitting. The complement need not have the rank of V. -/
theorem ks_extract_summand_model
    (decompose : ∀ x, ∃ a b : Multiset I, a + b = ambient ∧
      ∃ e : V ≃ₗ[R] model a, ∀ g v, e (ρ x g v) = action a g (e v)) :
    ∀ x, ∃ m ≤ ambient, ∃ e : V ≃ₗ[R] model m,
      ∀ g v, e (ρ x g v) = action m g (e v) := by
  intro x
  obtain ⟨a, b, h, e, he⟩ := decompose x
  exact ⟨a, Multiset.mem_powerset.mp (ks_multiplicities_mem_powerset h), e, he⟩

theorem ks_complement_image_representatives
    (decompose : ∀ x, ∃ a b : Multiset I, a + b = ambient ∧
      ∃ e : V ≃ₗ[R] model a, ∀ g v, e (ρ x g v) = action a g (e v)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ u : V ≃ₗ[R] V,
      (∀ g, u * ρ x g * u⁻¹ = ρ y g) ∧
      (fun t => u * t * u⁻¹) '' Set.range (ρ x) = Set.range (ρ y) :=
  finite_integral_summand_representatives ambient model action ρ
    (ks_extract_summand_model ambient model action ρ decompose)

end Q473Plus.Cad
