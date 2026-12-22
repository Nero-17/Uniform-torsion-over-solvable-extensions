import Q473Plus.Effect.StdPairBridge
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {r d p n : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
abbrev GrassTerms (a : ℕ) := List (ℚ × ((Fin a × Fin a) → ℕ))

def GrassSpec (Ω : Type) [Field Ω] (r d q : ℕ) (H : ℕ → ℕ)
    (eqs : Fin n → GrassTerms (chartCount r d)) : Prop :=
  ∀ L : (Fin (chartCount r d) → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d),
    (∀ i, (L (Pi.single i 1)).val = MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      (∏ j : Fin r, (X j : MvPolynomial (Fin r) Ω) ^ ((chartExpEnum r d i).val (0,j)).val)) →
    ∀ v : (Fin (chartCount r d) × Fin (chartCount r d)) → Ω,
    (∃ D : Submodule Ω (Fin (chartCount r d) → Ω),
      chartNormal (firstChartCode (q := q)) D (fun i j => v (i,j))) →
    ((∀ i, ((eqs i).map fun t => (t.1 : Ω) * ∏ j, v j ^ t.2 j).sum = 0) ↔
      ∃ U, HilbertLift (Ideal.span (Set.range fun i => (L (Pi.single i 1)).val -
        ∑ j, v (i,j) • (L (Pi.single j 1)).val)) U d H)

set_option maxHeartbeats 2000000 in
theorem GrassSpec.apply_chart (c : ℕ → k) (hc : c 0 = 1)
    (r d q : ℕ) (H : ℕ → ℕ) (eqs : Fin n → GrassTerms (chartCount r d))
    (B : GrassSpec Ω r d q H eqs)
    (slot : Fin (chartCount r d) → Fin (chartCount r d) → Fin p) (x : Fin p → Ω)
    (hx : holds c (chartNormalQuery 0 (chartStandard 0 r d) slot q) x) :
    (∀ i, ((eqs i).map fun t => (t.1 : Ω) * ∏ j, x (slot j.1 j.2) ^ t.2 j).sum = 0) ↔
      ∃ U, HilbertLift (Ideal.span (Set.range fun i =>
        (chartFormula 0 (chartStandard 0 r d) slot i).poly (familyCoeff c x))) U d H := by
  obtain ⟨L,basis⟩ := chart_standard_basis (Ω := Ω) c 0 hc r d
  rw [chartNormalQuery_spec c 0 _ _ _ x L basis] at hx
  have mon (i : Fin (chartCount r d)) := (basis i).symm
  simp only [chartStandard, chartPowerProduct_poly (algebraMap k Ω ∘ c) 0 (by simp [hc])] at mon
  have eq := B L mon (fun j => x (slot j.1 j.2)) ⟨_,hx⟩
  simp only [chartFormula_poly, basis]
  exact eq
end Q473Plus.Effect.RankTables.StandardChart

