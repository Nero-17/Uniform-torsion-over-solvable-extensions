import Q473Plus.Effect.ChartExtensionIso
import Q473Plus.Effect.AllChartGenerates
import Q473Plus.Effect.GeometricChartGate

namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

theorem chart_prime_extension {K I : Type} [Field K] [Fintype I] {X : Scheme.{0}}
    (Ω : Type) [Field Ω] [Algebra K Ω]
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] {n : ℕ} (e : Fin n ≃ I)
    (E : Fin n → List (Formula K (Fin n))) (r : allPatchRelations π g e E) (i : Fin n) :
    letI := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
    IsDomain (Ω ⊗[K] Γ(X,g ⁻¹ᵁ coordOpen (e i))) → (chartIdealOver Ω (E i)).IsPrime := by
  let _ := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
  intro h
  obtain ⟨a,_⟩ := chart_extension_iso Ω (fun j => g.app _ (coordRatio (e j) (e i)))
    (all_chart_generates π g e i) (E i) (r i)
  apply (Ideal.Quotient.isDomain_iff_prime _).mp
  exact a.symm.injective.isDomain _ 

end Q473Plus.Effect.Payload
