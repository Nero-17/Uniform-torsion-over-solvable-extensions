import Cartier473Support
import RealDense
import Dense09

open AlgebraicGeometry CategoryTheory

namespace Cartier473

/-- Density on every fibre of a jointly surjective family implies density
on the total space. Pull back the test open, not a dense subset. -/
theorem fiber_avoids11 {B : Type*} {Y : Scheme.{0}}
    (X : B → Scheme.{0}) (f : ∀ b, X b ⟶ Y)
    (cover : ∀ y : Y, ∃ b, ∃ x : X b, f b x = y)
    (H : Y.IdealSheafData) (fin : (irreducibleComponents Y).Finite)
    (support : ∀ b, ((H.comap (f b)).support : Set (X b)) =
      (f b) ⁻¹' (H.support : Set Y))
    (avoids : ∀ b, ∀ C ∈ irreducibleComponents (X b),
      ¬ C ⊆ ((H.comap (f b)).support : Set (X b))) :
    ∀ C ∈ irreducibleComponents Y, ¬ C ⊆ (H.support : Set Y) := by
  apply real_dense_avoids fin H
  rw [dense_iff_inter_open]
  rintro U hU ⟨y, hy⟩
  obtain ⟨b, x, rfl⟩ := cover y
  have hd := dense_off_support (X b) (H.comap (f b)) (avoids b)
  rw [support b] at hd
  obtain ⟨z, hz, hoff⟩ := hd.inter_open_nonempty ((f b) ⁻¹' U)
    (hU.preimage (f b).continuous) ⟨x, hy⟩
  exact ⟨f b z, hz, hoff⟩

end Cartier473
