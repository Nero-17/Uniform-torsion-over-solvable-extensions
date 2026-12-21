import Q473HilbertLengthsBound

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

/-- A nonzero kernel cuts out a proper closed set. Incomparability of
fibres forces strict dimension loss on a branch mapping into that set. -/
theorem hilbert473_proper_image_drop
    {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B) (bad : ¬ Function.Injective f)
    (incomp : ∀ I J : Ideal B, I.IsPrime → J.IsPrime → I < J →
      Ideal.comap f.toRingHom I ≠ Ideal.comap f.toRingHom J) :
    sSup (hilbert473Lengths B) < sSup (hilbert473Lengths A) := by
  by_contra! le
  have nonempty : (hilbert473Lengths B).Nonempty := by
    have short : StrictMono (fun _ : Fin 1 => (⊥ : Ideal B)) := by
      intro i j hij
      omega
    exact ⟨0, (fun _ : Fin 1 => (⊥ : Ideal B)), fun _ => inferInstance, short⟩
  let n := sSup (hilbert473Lengths B)
  have attained : n ∈ hilbert473Lengths B :=
    Nat.sSup_mem nonempty (hilbert473_lengths_bounded K B)
  obtain ⟨p,hp,chain⟩ := attained
  apply bad
  refine hilbert473_injective_of_prime_chain f.toRingHom n ?_ p hp chain incomp
  intro c hc sc
  have mem : n+1 ∈ hilbert473Lengths A := ⟨c,hc,sc⟩
  exact Nat.not_succ_le_self n ((le_csSup (hilbert473_lengths_bounded K A) mem).trans le)

theorem hilbert473_integral_of_pure_branches
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (U : X → Set X) (ho : ∀ x, IsOpen (U x))
    (hi : ∀ x, IsIrreducible (U x)) (hx : ∀ x, x ∈ U x)
    (A B : X → Type) [∀ x, CommRing (A x)] [∀ x, IsDomain (A x)]
    [∀ x, CommRing (B x)] [∀ x, IsDomain (B x)]
    [∀ x, Algebra K (A x)] [∀ x, Algebra K (B x)]
    [∀ x, Algebra.FiniteType K (A x)] [∀ x, Algebra.FiniteType K (B x)]
    (f : ∀ x, A x →ₐ[K] B x)
    (source : ∀ x, PrimeSpectrum (B x) → X)
    (target : ∀ x, PrimeSpectrum (A x) → Y)
    (sinj : ∀ x, Function.Injective (source x))
    (op : ∀ x, IsOpenMap (target x))
    (inside : ∀ x t, source x t ∈ U x)
    (square : ∀ x t, g (source x t) =
      target x (PrimeSpectrum.comap (f x).toRingHom t))
    (a : X)
    (targetDim : ∀ x, sSup (hilbert473Lengths (A x)) = sSup (hilbert473Lengths (A a)))
    (pureDim : ∀ x, sSup (hilbert473Lengths (B x)) = sSup (hilbert473Lengths (B a)))
    (dominantDim : sSup (hilbert473Lengths (A a)) ≤ sSup (hilbert473Lengths (B a))) :
    IsIntegral X := by
  refine hilbert473_integral_of_affine_patches g bij U ho hi hx A B f ?_
    source target op inside square
  intro x
  by_contra bad
  have drop := hilbert473_proper_image_drop (f x) bad (by
    intro I J hI hJ lt eq
    let i : PrimeSpectrum (B x) := ⟨I,hI⟩
    let j : PrimeSpectrum (B x) := ⟨J,hJ⟩
    have e : PrimeSpectrum.comap (f x).toRingHom i =
        PrimeSpectrum.comap (f x).toRingHom j := PrimeSpectrum.ext eq
    have ij : i = j := sinj x (bij.1 ((square x i).trans
      ((congrArg (target x) e).trans (square x j).symm)))
    exact lt.ne (congrArg PrimeSpectrum.asIdeal ij))
  rw [pureDim x, targetDim x] at drop
  exact (not_lt_of_ge dominantDim) drop

end Q473Plus.Effect.Payload

