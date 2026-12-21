import InitialFamily50
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem image_family50 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (base : ∀ X ∈ L, normalizedFamily24 ((D 0).map τ) X) :
    ∀ h, ∀ X ∈ bracketWords24 L h, normalizedFamily24 ((D h).map τ) X := by
  intro h
  induction h with
  | zero => exact base
  | succ h ih =>
    intro Z hZ
    rw [bracketWords24] at hZ
    obtain ⟨X,hX,Y,hY,rfl⟩ := hZ
    obtain ⟨a,A,r,ma,ea,ha,hA⟩ := ih X hX
    obtain ⟨b,B,s,mb,eb,hb,hB⟩ := ih Y hY
    obtain ⟨C,hc,hC,ec⟩ := bracket_step24 a b A B r s ha hb hA hB ea eb
    refine ⟨fun n => ⁅a n,b n⁆, C, fun n => r n + s n, ?_, ec, hc, hC⟩
    intro n
    obtain ⟨g,hg,eg⟩ := ma n
    obtain ⟨t,ht,et⟩ := mb n
    change ⁅a n, b n⁆ ∈ (D (h+1)).map τ
    rw [← eg, ← et]
    exact derived_commutator_image24 τ D h (step h) g t hg ht

theorem image_derived_zero50 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (start : ∀ X ∈ L, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (h : ℕ) (deep : ∀ X ∈ L, ∃ m : ℕ,
      (p : ℤ_[p]) ^ m • X ∈ Submodule.span ℤ_[p] (bracketWords24 L h))
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (x : Fin d → ℤ_[p]) (fixed : ∀ a : D h, (τ a.val).val *ᵥ x = x) : x = 0 := by
  refine derived_span_zero24 ((D h).map τ) (bracketWords24 L h) L
    (image_family50 τ D step L ?_ h) deep none x ?_
  · intro X hX
    obtain ⟨Z,r,u,hr,mem,hu⟩ := start X hX
    exact initial_family50 ((D 0).map τ) X Z r hr u mem hu

  · rintro u ⟨a,ha,rfl⟩
    exact fixed ⟨a,ha⟩

end Q473Plus.Lie.Grid.Model



