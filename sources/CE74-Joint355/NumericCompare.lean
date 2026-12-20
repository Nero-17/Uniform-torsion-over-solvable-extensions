import NumericChartData
import Q473Plus.Effect.ChartPoint
import Q473Plus.Effect.AtlasEnumeration
namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query PrimeSpectrum GeometricFamily.Ranked.ChildTags
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}

abbrev NumericSystem (K : Type) (n : ℕ) := Σ m : ℕ, Fin m → Formula K (Fin n)

def numericCompare (solve : Query K Empty → Bool) (target : Query K (Fin n))
    (v : NumericSystem K n) : Bool :=
  solve (sameOnChart (patchBase []) (patchBase (List.ofFn v.2)) target)

noncomputable def numericKernel (y : Fin n → Ω) : PrimeSpectrum (MvPolynomial (Fin n) K) :=
  PrimeSpectrum.comap (MvPolynomial.aeval (R := K) y).toRingHom (⟨⊥,inferInstance⟩ : PrimeSpectrum Ω)

theorem numericKernel_spec (y : Fin n → Ω) (v : NumericSystem K n) :
    Atlas.Query.holds id (patchBase (List.ofFn v.2)) y ↔
      numericKernel (K := K) y ∈ zeroLocus (Query.equations id v.2 : Set (MvPolynomial (Fin n) K)) := by
  rw [patchBase_spec]
  change _ ↔ Query.equations id v.2 ≤ (numericKernel (K := K) y).asIdeal
  unfold Query.equations
  rw [Ideal.span_le]
  constructor
  · intro h
    rintro _ ⟨i,rfl⟩
    change MvPolynomial.aeval y ((v.2 i).poly id) = 0
    rw [expression_aeval]
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    rw [← expression_aeval]
    exact h ⟨i,rfl⟩

theorem numericCompare_spec (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (onto : Function.Surjective (numericKernel (K := K) (Ω := Ω) (n := n)))
    (target : Query K (Fin n)) (Z : Set (PrimeSpectrum (MvPolynomial (Fin n) K)))
    (spec : ∀ y : Fin n → Ω, Atlas.Query.holds id target y ↔ numericKernel (K := K) y ∈ Z)
    (v : NumericSystem K n) :
    numericCompare solve target v = true ↔
      zeroLocus (Query.equations id v.2 : Set (MvPolynomial (Fin n) K)) = Z := by
  rw [numericCompare,correct,sameOnChart_spec]
  constructor
  · intro h
    ext p
    obtain ⟨y,rfl⟩ := onto p
    exact (numericKernel_spec y v).symm.trans
      ((h y ((patchBase_spec [] y).mpr (by simp))).trans (spec y))
  · intro h y _
    rw [numericKernel_spec,h,spec]
end Q473Plus.Effect.Payload

