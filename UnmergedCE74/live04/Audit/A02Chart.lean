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
  have hd := (family_chart_basic_open_dense J h hc i).image
    (e i).symm.continuous (e i).symm.surjective
  apply hd.mono
  rintro _ ⟨y, hy, rfl⟩
  intro hx
  have hm := support i ((e i).symm y) hx
  rw [Homeomorph.apply_symm_apply] at hm
  exact hy hm

end Cartier473
