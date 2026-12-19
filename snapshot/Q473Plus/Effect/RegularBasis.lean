import Q473Plus.Effect.OverlapTable
import Q473Plus.Effect.LocalCoordinateInj
import Q473Plus.Effect.LocalMinorBasis
namespace Q473Plus.Effect.Payload.CrossChart
open Module KaehlerDifferential
variable {K S F : Type} [Field K] [CommRing S] [IsDomain S] [Algebra K S]
  [Algebra.Smooth K S] [Field F] [Algebra K F] [Algebra S F] [IsScalarTower K S F]
  [IsFractionRing S F] [FiniteDimensional F (KaehlerDifferential K F)] {m : ℕ}

theorem regular_basis (A : CrossChart K F m)
    (dim : finrank F (KaehlerDifferential K F) = m) (reg : A.regularFrame S) :
    ∃ (b : Basis (Fin m) S (KaehlerDifferential K S)) (x : Fin m → S),
      (∀ i, b i = D K S (x i)) ∧
      overlapBasis F (nonZeroDivisors S) b = A.basis dim := by
  obtain ⟨x,t,hx,hu⟩ := reg
  obtain ⟨s,hs⟩ := local_coordinate_extend F t
  have inj : Function.Injective s := by
    apply LinearMap.injective_of_linearIndependent (A.basis dim).span_eq
    have h := hu.map (algebraMap S F)
    rw [RingHom.map_det] at h
    have e : (Matrix.of fun i j => s (A.basis dim j) i) =
        (algebraMap S F).mapMatrix (Matrix.of fun i j => t (D K S (x j)) i) := by
      ext i j
      change s (A.basis dim j) i = algebraMap S F (t (D K S (x j)) i)
      rw [show A.basis dim j = D K F (A.samples j) from (A.basis_exists dim).choose_spec j,
        hx,← map_D K K S F,hs]
    rw [← e] at h
    exact Matrix.linearIndependent_cols_of_det_ne_zero h.ne_zero
  have ht := local_coordinate_inj F t s hs inj
  obtain ⟨b,hb⟩ := local_minor_basis (fun i => D K S (x i)) t ht hu
  refine ⟨b,x,hb,?_⟩
  apply DFunLike.ext
  intro i
  rw [overlapBasis_D F (nonZeroDivisors S) b x hb,
    show A.basis dim i = D K F (A.samples i) from (A.basis_exists dim).choose_spec i,hx]
end Q473Plus.Effect.Payload.CrossChart
