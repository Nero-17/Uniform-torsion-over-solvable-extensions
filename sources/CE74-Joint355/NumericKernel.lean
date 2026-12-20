import NumericCompare
import Q473Plus.Effect.ImageLift
namespace Q473Plus.Effect.Payload
open Atlas.Query PrimeSpectrum Cardinal

theorem numericKernel_onto {K Ω : Type} [Field K] [Countable K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (large : ℵ₀ < #Ω) {n : ℕ} :
    Function.Surjective (numericKernel (K := K) (Ω := Ω) (n := n)) := by
  classical
  intro p
  let D := MvPolynomial (Fin n) K ⧸ p.asIdeal
  let F := FractionRing D
  haveI : IsDomain D := Ideal.Quotient.isDomain _
  have : Countable D := Function.Surjective.countable
    (Ideal.Quotient.mk_surjective (I := p.asIdeal))
  have : Countable F := by
    let φ : D × D → F := fun z => algebraMap D F z.1 / algebraMap D F z.2
    apply Function.Surjective.countable (f := φ)
    intro z
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective D z
    exact ⟨(a,b),rfl⟩
  obtain ⟨σ,hσ⟩ := extend_countable large (algebraMap K F) (algebraMap K Ω)
  let τ : F →ₐ[K] Ω := ⟨σ,fun a => DFunLike.congr_fun hσ a⟩
  let q := Ideal.Quotient.mkₐ K p.asIdeal
  let f := (τ.comp (IsScalarTower.toAlgHom K D F)).comp q
  let x := fun i => f (MvPolynomial.X i)
  have eq : MvPolynomial.aeval (R := K) x = f := by ext; simp [x]
  refine ⟨x,PrimeSpectrum.ext ?_⟩
  ext a
  change MvPolynomial.aeval x a = 0 ↔ a ∈ p.asIdeal
  rw [eq]
  change τ (algebraMap D F (q a)) = 0 ↔ _
  have hz : τ (algebraMap D F 0) = 0 := by rw [map_zero,map_zero]
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((IsFractionRing.injective D F) (τ.injective (h.trans hz.symm)))
  · intro h
    have hq : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [hq]
    exact hz
end Q473Plus.Effect.Payload
