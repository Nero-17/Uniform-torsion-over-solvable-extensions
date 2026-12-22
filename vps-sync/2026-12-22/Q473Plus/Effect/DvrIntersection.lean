import Q473Plus.Effect.EmbeddedDVR
import Q473Plus.Effect.DenominatorPrincipal
import Q473Plus.Effect.DenominatorIntegral
namespace Q473Plus.Effect.Degree
variable {K : Type} [Field K] (A : Subring K) [IsNoetherianRing A] [IsIntegrallyClosed A] [IsFractionRing A K]

theorem dvr_intersection (x : K)
    (h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → A ≤ O.toSubring →
      (∀ t : K, t ∈ O → ∃ s : K, s ∈ A ∧ s * t ∈ A ∧ s ≠ 0 ∧ s⁻¹ ∈ O) → x ∈ O) :
    x ∈ A := by
  by_contra hx
  obtain ⟨a,hy,hp⟩ := maximal_denominator A x hx
  let y := (a : K) * x
  let P := denominatorIdeal A y
  letI : P.IsPrime := hp
  obtain ⟨z,w,hz,hw,he⟩ := denominator_escape A y hy
  let B := Localization.AtPrime P
  have eq := denominator_principal A y P rfl z w hz hw he B
  have nz : z ≠ 0 := by
    rintro rfl
    have ew : w = 0 := Subtype.ext (he.trans (zero_mul _))
    exact hw (ew.symm ▸ P.zero_mem)
  have no : ¬ IsField B := by
    intro field
    have zero : Ideal.span {algebraMap A B z} = ⊥ :=
      eq.symm.trans (IsLocalRing.isField_iff_maximalIdeal_eq.mp field)
    have inj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
    exact nz (inj ((Ideal.span_singleton_eq_bot.mp zero).trans (map_zero _).symm))
  have prin : (IsLocalRing.maximalIdeal B).IsPrincipal := ⟨algebraMap A B z,eq⟩
  haveI : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B no).out 1 5).mpr prin
  obtain ⟨O,hd,ha,hs⟩ := embedded_dvr A P
  have clear (t : K) (ht : t ∈ O) : ∃ s : K, s ∈ A ∧ s*t ∈ A ∧ s ≠ 0 ∧ s⁻¹ ∈ O := by
    obtain ⟨s,_,ht'⟩ := hs t ht
    exact ⟨s,s.property,ht'⟩
  have hyO : y ∈ O := O.toSubring.mul_mem (ha a.property) (h O hd ha clear)
  obtain ⟨b,hb,mem⟩ := hs y hyO
  exact hb mem.1
end Q473Plus.Effect.Degree
