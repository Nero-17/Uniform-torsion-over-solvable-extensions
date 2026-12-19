import Q473Plus.Lie.PrincipalField
import Q473Plus.Lie.FullStable
namespace Q473Plus.Lie.Primes
open Q473.Main Q473.ModelBridge Q473.Limit Q473.PrimeBridge Q473.Variety Q473.DepthBridge Q473.Rank Q473.GroupTheory
variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]

theorem principalTwo_actual
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (T : ∀ i, TorusAction i (ρ i))
    (comparison : IntegralComparison) (quotients : HasFiniteQuotients)
    (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (r : ℕ) (hr : 0 < r) (hr' : r ≤ 2*g) :
    letI := padicBlockAction p (Fin (2*g)) (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
    ∀ k : ℕ, 0 < k → ∀ S : Set ↥(padicLattice p (Fin r × Fin (2*g))),
    (∃ W : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k)),
      ∀ x, padicReduction p (Fin r × Fin (2*g)) k x ∈ W ↔ x ∈ S) →
    (∀ z ∈ principalTwo p (2*g)
      (LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c)).range,
      Set.MapsTo (z • ·) S S) →
    ∃ j : ProductEntry (2*(2*g^2)) (d*p^(2*(2*g)^2)), ActualQuotient j.variety (ρ i) c S k (r*g) := by
  let := padicBlockAction p (Fin (2*g)) (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
  intro k hk S hS hstable
  let τ := LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c)
  have hc : Continuous τ := LayerCoordinates.continuous_representation (Gal i.K) (torusFamily ρ T i p c)
    (hgroup := inferInstanceAs (IsTopologicalGroup (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)))
    (fun x => i.variety.point_stabilizer_isOpen x)
  obtain ⟨F,hF,_,hdeg,hfix,_⟩ := principalTwo_field p (2*g) τ hc
  let : FiniteDimensional i.K F := hF
  let : NumberField F := NumberField.of_module_finite i.K F
  let Γ : Subgroup (Gal i.K) := ⊤
  let V := ((principalTwo p (2*g) τ.range).comap τ).subgroupOf Γ
  have hv : IsOpen (V : Set Γ) := (principalTwo_preimage p (2*g) τ hc).1.preimage continuous_subtype_val
  have hp : 0 < V.index := by
    change 0 < (((principalTwo p (2*g) τ.range).comap τ).relIndex ⊤)
    rw [Subgroup.relIndex_top_right]
    have hpos : 0 < F.fixingSubgroup.index := by
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos
    rw [hfix] at hpos
    exact hpos
  have hf : F.fixingSubgroup = V.map Γ.subtype := by
    rw [hfix]
    unfold V Subgroup.subgroupOf
    rw [Subgroup.map_comap_eq,Γ.range_subtype]
    simp [Γ]
    rfl
  have hq := full_individual_of_products ρ T (products_of_comparison comparison) quotients
    (fun A => comparison.complex A)
  obtain ⟨A,hA,hactual⟩ := hq i p c V hv hp F hF hf r hr k hk S hS (fun z hz => hstable (τ z.val) hz)
  let j : ProductEntry (2*(2*g^2)) (d*p^(2*(2*g)^2)) := {
    K := ↥F
    variety := A
    dimension := by rw [hA,pow_two,← mul_assoc 2 g g]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g hr')
    degree := hdeg.trans (Nat.mul_le_mul_right _ i.degree) }
  exact ⟨j,hactual⟩
end Q473Plus.Lie.Primes
