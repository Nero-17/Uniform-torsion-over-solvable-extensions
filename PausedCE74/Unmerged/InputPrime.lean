import RealPrime

open AlgebraicGeometry

namespace Cartier473

theorem input_affine_chart_dense {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] (J : ∀ i, Ideal (R i)) (h : ∀ i, R i)
    (hc : ∀ i, {x : R i | h i * x ∈ J i} = (J i : Set (R i)))
    {X : Scheme.{0}} (U : ι → X.affineOpens)
    (e : ∀ i, ↥((U i).1) ≃ₜ PrimeSpectrum (R i ⧸ J i))
    (i : ι) :
    Dense ((e i) ⁻¹' (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (J i) (h i)) :
      Set (PrimeSpectrum (R i ⧸ J i)))) := by
  intro x
  rw [mem_closure_iff]
  intro V ho hv
  obtain ⟨y, hy, hd⟩ := (family_chart_basic_open_dense J h hc i).inter_open_nonempty
    ((e i).symm ⁻¹' V) (ho.preimage (e i).symm.continuous)
    ⟨e i x, by rw [Set.mem_preimage, Homeomorph.symm_apply_apply]; exact hv⟩
  refine ⟨(e i).symm y, hy, ?_⟩
  rw [Set.mem_preimage, Homeomorph.apply_symm_apply]
  exact hd

end Cartier473
