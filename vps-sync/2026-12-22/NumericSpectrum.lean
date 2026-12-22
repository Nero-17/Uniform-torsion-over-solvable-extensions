import NumericLift
namespace Q473Plus.Effect.Payload
open PrimeSpectrum

theorem numericSpectrumCover {K I T : Type} [Field K] [Fintype I] [Nonempty T]
    {J : I → Type} [∀ i, Fintype (J i)]
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (Z : Set T) (fin : Z.Finite) (A : ∀ i, Set (MvPolynomial (J i) K))
    (j : ∀ i, ↥(zeroLocus (Ideal.span (A i) : Set (MvPolynomial (J i) K))) ↪ Z)
    (covers : ∀ z : Z, ∃ i p, j i p = z) :
    ∃ chart : ∀ i, (J i → L) → T, NumericCover Z chart A := by
  classical
  let pt := fun i (x : J i → L) =>
    PrimeSpectrum.comap (MvPolynomial.aeval (R := K) x).toRingHom
      (⟨⊥,inferInstance⟩ : PrimeSpectrum L)
  let chart := fun i (x : J i → L) =>
    if h : pt i x ∈ zeroLocus (Ideal.span (A i) : Set (MvPolynomial (J i) K))
    then (j i ⟨pt i x,h⟩).val else Classical.arbitrary T
  refine ⟨chart,fun i => ⟨j i⟩,?_⟩
  intro z hz
  obtain ⟨i,p,hp⟩ := covers ⟨z,hz⟩
  haveI : Finite ↥Z := fin.to_subtype
  have hf := Set.finite_coe_iff.mp (Finite.of_injective (j i) (j i).injective)
  obtain ⟨x,hx,eq⟩ := numericPrimeLift L (A i) hf p.val p.property
  have ep : pt i x = p.val := PrimeSpectrum.ext eq
  have h : pt i x ∈ zeroLocus (Ideal.span (A i) : Set (MvPolynomial (J i) K)) :=
    ep.symm ▸ p.property
  refine ⟨i,x,hx,?_⟩
  change (if h : pt i x ∈ zeroLocus (Ideal.span (A i) : Set (MvPolynomial (J i) K))
    then (j i ⟨pt i x,h⟩).val else Classical.arbitrary T) = z
  rw [dif_pos h, show (⟨pt i x,h⟩ : ↥(zeroLocus
    (Ideal.span (A i) : Set (MvPolynomial (J i) K)))) = p from Subtype.ext ep,hp]

end Q473Plus.Effect.Payload
