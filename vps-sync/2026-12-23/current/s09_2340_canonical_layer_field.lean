import Q473Plus.Lie.PrincipalProduct

namespace Q473.CE74.Tower2340
open Q473.Main Q473.ModelBridge Q473.Limit Q473.PrimeBridge Q473.Variety
open Q473.DepthBridge Q473.Rank Q473.GroupTheory Q473Plus.Lie.Primes

theorem canonical_layer_field {g d : ℕ} {H : Member g d → Type}
    [∀ j, AddCommGroup (H j)]
    (ρ : ∀ j : Member g d, MemberOrder j →+* Module.End ℤ (H j))
    (T : ∀ j, TorusAction j (ρ j))
    (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) :
    let τ := LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c)
    let V := (Q473Plus.principalTwo p (2*g) τ.range).comap τ
    let F := IntermediateField.fixedField V
    F.fixingSubgroup = V ∧ FiniteDimensional i.K F ∧
      Module.finrank ℚ F ≤ d * p^(2*(2*g)^2) ∧
      ∀ E : IntermediateField i.K (AlgebraicClosure i.K), E.fixingSubgroup = V → E = F := by
  intro τ V F
  have hc : Continuous τ :=
    LayerCoordinates.continuous_representation (Gal i.K) (torusFamily ρ T i p c)
      (hgroup := inferInstanceAs (IsTopologicalGroup
        (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)))
      (fun x => i.variety.point_stabilizer_isOpen x)
  have uniq : ∀ E : IntermediateField i.K (AlgebraicClosure i.K),
      E.fixingSubgroup = V → E = F := by
    intro E h
    change E = IntermediateField.fixedField V
    rw [← h, InfiniteGalois.fixedField_fixingSubgroup]
  obtain ⟨E, hfin, _, hdeg, hfix, _⟩ := Q473Plus.principalTwo_field p (2*g) τ hc
  refine ⟨?_, ?_, ?_, uniq⟩
  · rw [← uniq E hfix]
    exact hfix
  · rw [← uniq E hfix]
    exact hfin
  · rw [← uniq E hfix]
    exact hdeg.trans (Nat.mul_le_mul_right _ i.degree)

end Q473.CE74.Tower2340
#print axioms Q473.CE74.Tower2340.canonical_layer_field
