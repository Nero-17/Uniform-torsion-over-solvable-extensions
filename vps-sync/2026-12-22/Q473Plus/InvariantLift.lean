import Q473Plus.InvariantFinite
namespace Q473Plus
variable {G R L : Type} [Group G] [CommRing R] [Algebra ℚ R]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
theorem invariant_lift (σ : G →* (R ≃ₐ[ℚ] R)) [Finite G] [Algebra.FiniteType ℚ R]
    [Field L] [Algebra ℚ L] [IsAlgClosed L] (x : invariantAlgebra σ →ₐ[ℚ] L) :
    ∃ y : R →ₐ[ℚ] L, ∀ r : invariantAlgebra σ, y r.val = x r := by
  classical
  let B := invariantAlgebra σ
  have fin : Module.Finite B R := (invariant_finite σ).2
  let P : Ideal B := RingHom.ker x.toRingHom
  have prime : P.IsPrime := RingHom.ker_isPrime _
  have sub : Ideal.under B (⊥ : Ideal R) ≤ P := by
    intro r hr
    have hz : r = 0 := Subtype.ext (show r.val = 0 from hr)
    exact hz.symm ▸ P.zero_mem
  obtain ⟨Q,_,hq,eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal R) sub
  let D := B ⧸ Q.under B
  let z : D →ₐ[ℚ] L := Ideal.Quotient.liftₐ _ x (by
    intro a ha
    rw [eq] at ha
    exact ha)
  let instDL : Algebra D L := z.toRingHom.toAlgebra
  have tf : Module.IsTorsionFree D L := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    apply (injective_iff_map_eq_zero z.toRingHom).mpr
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem,eq]
    exact ha
  have tr : Module.IsTorsionFree D (R ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.quotientMap_injective
  have fint : Module.Finite D (R ⧸ Q) := Module.Finite.of_restrictScalars_finite B _ _
  let w : R ⧸ Q →ₐ[D] L := IsAlgClosed.lift
  let y := w.toRingHom.comp (Ideal.Quotient.mk Q)
  have hy (r : B) : y r.val = x r := w.commutes (Ideal.Quotient.mk (Q.under B) r)
  refine ⟨{ y with commutes' := ?_ },hy⟩
  intro q
  exact (hy (algebraMap ℚ B q)).trans (x.commutes q)
end Q473Plus

