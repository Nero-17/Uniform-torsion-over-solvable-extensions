import Cartier473Hyperplane

open AlgebraicGeometry

namespace Cartier473

/-- Turn the equations on a fixed affine cover into the ambient chart
condition for pullback_power_cartier. -/
theorem charts_of_cover {P : Scheme.{0}} {ι : Type*} (H : P.IdealSheafData)
    (U : ι → P.affineOpens) (s : ∀ j, Γ(P, (U j).1))
    (cover : ∀ p : P, ∃ j, p ∈ (U j).1)
    (eqs : ∀ j, H.ideal (U j) = Ideal.span {s j}) :
    ∀ p : P, ∃ V : P.affineOpens, p ∈ V.1 ∧
      ∃ t : Γ(P, V.1), H.ideal V = Ideal.span {t} := by
  intro p
  obtain ⟨j, hj⟩ := cover p
  exact ⟨U j, hj, s j, eqs j⟩

theorem charts_of_cover_dvd {P : Scheme.{0}} {ι : Type*} (H : P.IdealSheafData)
    (U : ι → P.affineOpens) (s : ∀ j, Γ(P, (U j).1))
    (cover : ∀ p : P, ∃ j, p ∈ (U j).1)
    (eqs : ∀ j, ∀ t : Γ(P, (U j).1), t ∈ H.ideal (U j) ↔ s j ∣ t) :
    ∀ p : P, ∃ V : P.affineOpens, p ∈ V.1 ∧
      ∃ t : Γ(P, V.1), H.ideal V = Ideal.span {t} := by
  apply charts_of_cover H U s cover
  intro j
  ext t
  exact (eqs j t).trans Ideal.mem_span_singleton.symm

end Cartier473
