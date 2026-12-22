import Q473Plus.Surface.SexticDensity
namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Filter Topology
open scoped Polynomial
noncomputable section
open Classical


def hasAllPeriods (J : Polynomial ℚ → AbelianVariety ℚ → Prop) (a : Fin 6 → ℤ) : Prop :=
    ∃ A : AbelianVariety ℚ, J (sextic a) A ∧ A.dim = 2 ∧
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) ∧
    ∀ {I : Type} [Fintype I] (q b L : I → ℕ), (∀ i, 2 ≤ q i) →
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ),
        FiniteDimensional ℚ E ∧ ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
        ∀ h : ℕ, Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
            ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ b i [MOD q i] then L i else 0))

theorem indexed_hasAllPeriods {J : Polynomial ℚ → AbelianVariety ℚ → Prop}
    (analytic : GeometricUniformisation)
    (ref : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → FreeLieReferences p)
    {a : Fin 6 → ℤ} (ha : indexedSextic J a) : hasAllPeriods J a := by
  obtain ⟨A,hA,dim,C,polar,image⟩ := ha
  exact ⟨A,hA,dim,fixed_four_periods A C polar analytic ref dim image⟩

theorem sextic_period_density {J : Polynomial ℚ → AbelianVariety ℚ → Prop} (d : sexticDensity J)
    (analytic : GeometricUniformisation)
    (ref : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → FreeLieReferences p) :
    Tendsto (fun B : ℕ =>
      (((sexticBox B).filter (fun a => indexedSextic J a ∧ hasAllPeriods J a)).card : ℝ) /
      (sexticBox B).card) atTop (𝓝 1) := by
  have e (B : ℕ) : (sexticBox B).filter (fun a => indexedSextic J a ∧ hasAllPeriods J a) =
      (sexticBox B).filter (indexedSextic J) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,indexed_hasAllPeriods analytic ref h.2⟩⟩
  simp only [e]
  exact d
end
end Q473Plus.Surface
