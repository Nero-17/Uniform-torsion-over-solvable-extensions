import Q473HilbertFullLength
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

theorem hilbert473_lengths_bounded (K R : Type) [Field K] [CommRing R]
    [Algebra K R] [ft : Algebra.FiniteType K R] : BddAbove (hilbert473Lengths R) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ft
  have bound : ringKrullDim R ≤ (Nat.card (Fin n) : WithBot ℕ∞) := by
    refine (ringKrullDim_le_of_surjective f.toRingHom hf).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
  refine ⟨Nat.card (Fin n), ?_⟩
  rintro m ⟨p,hp,chain⟩
  let series : LTSeries (PrimeSpectrum R) :=
    { length := m
      toFun := fun i => ⟨p i, hp i⟩
      step := fun i => chain (Fin.castSucc_lt_succ i) }
  have lower : (m : WithBot ℕ∞) ≤ ringKrullDim R := by
    change (series.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R)
    exact le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : WithBot ℕ∞)) series
  have hm := lower.trans bound
  rw [Nat.cast_le] at hm
  exact hm

theorem hilbert473_finite_type_patch
    {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {X Y : Scheme.{0}} (g : X ⟶ Y) (U : Set X)
    (f : A →ₐ[K] B)
    (dim : sSup (hilbert473Lengths A) ≤ sSup (hilbert473Lengths B))
    (ginj : Function.Injective g)
    (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y)
    (sinj : Function.Injective source) (op : IsOpenMap target)
    (inside : ∀ t, source t ∈ U)
    (square : ∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' U :=
  hilbert473_full_length_patch g U f (hilbert473_lengths_bounded K A)
    (hilbert473_lengths_bounded K B) dim ginj source target sinj op inside square

end Q473Plus.Effect.Payload
