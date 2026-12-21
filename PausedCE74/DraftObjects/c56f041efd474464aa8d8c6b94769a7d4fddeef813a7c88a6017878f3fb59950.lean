import RealPrime

open AlgebraicGeometry

namespace Cartier473

theorem a02_chart_complement_dense {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] (J : ∀ i, Ideal (R i)) (h : ∀ i, R i)
    (hc : ∀ i, {x : R i | h i * x ∈ J i} = (J i : Set (R i)))
    {X : Scheme.{0}} (U : ι → X.affineOpens)
    (e : ∀ i, ↥((U i).1) ≃ₜ PrimeSpectrum (R i ⧸ J i))
    (H : X.IdealSheafData)
    (support : ∀ i (x : ↥((U i).1)), x.val ∈ (H.support : Set X) →
      Ideal.Quotient.mk (J i) (h i) ∈ (e i x).asIdeal)
    (i : ι) :
    Dense ((Subtype.val : ↥((U i).1) → X) ⁻¹' ((H.support : Set X)ᶜ)) := by
  intro x
  rw [mem_closure_iff]
  intro V hv hx
  have hd := family_chart_basic_open_dense J h hc i
  obtain ⟨y, hy, hb⟩ := (mem_closure_iff.mp (hd (e i x)))
    ((e i).symm ⁻¹' V) (hv.preimage (e i).symm.continuous)
    (by change (e i).symm (e i x) ∈ V; simpa using hx)
  refine ⟨(e i).symm y, hy, ?_⟩
  intro hs
  have hm := support i ((e i).symm y) hs
  rw [Homeomorph.apply_symm_apply] at hm
  exact hb hm

end Cartier473
