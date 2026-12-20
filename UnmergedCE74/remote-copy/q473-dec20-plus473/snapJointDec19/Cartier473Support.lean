import Cartier473Dense

open AlgebraicGeometry

namespace Cartier473

theorem unit_off_support (X : Scheme.{0}) (H : X.IdealSheafData)
    (U : X.affineOpens) (s : Γ(X, U.1)) (eq : H.ideal U = Ideal.span {s})
    (x : X) (hx : x ∉ H.support) (hu : x ∈ U.1) :
    IsUnit (X.presheaf.germ U.1 x hu s) := by
  rw [← X.mem_basicOpen s x hu]
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hu, eq,
    X.zeroLocus_span, X.zeroLocus_singleton] at hx
  exact not_not.mp hx

theorem dense_off_support (X : Scheme.{0}) (H : X.IdealSheafData)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X)) :
    Dense (H.support : Set X)ᶜ := by
  apply dense_of_no_component X ⟨_, H.isClosed_supportSet.isOpen_compl⟩
  intro C hC
  obtain ⟨x, hx, h⟩ := Set.not_subset.mp (avoids C hC)
  exact ⟨x, hx, h⟩

end Cartier473
