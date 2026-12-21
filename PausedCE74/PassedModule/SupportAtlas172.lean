import ResidueCartier158
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {X : Scheme.{0}} {ι : Type}
theorem supportAtlas172 (I : X.IdealSheafData)
    (U : ι → X.affineOpens) (s : ∀ j, Γ(X,(U j).1))
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1)
    (eq : ∀ j, I.ideal (U j) = Ideal.span {s j}) :
    (I.support : Set X)ᶜ = ⋃ j, (X.basicOpen (s j) : Set X) ∧
    (∀ j, (I.support : Set X)ᶜ ∩ ((U j).1 : Set X) = (X.basicOpen (s j) : Set X)) ∧
    (∀ j k, (X.basicOpen (s j) : Set X) ∩ ((U k).1 : Set X) =
      (X.basicOpen (s k) : Set X) ∩ ((U j).1 : Set X)) := by
  have localEq (j : ι) (x : X) (hx : x ∈ (U j).1) :
      x ∉ I.support ↔ x ∈ X.basicOpen (s j) := by
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U j) hx,
      eq j, X.zeroLocus_span, X.zeroLocus_singleton]
    exact not_not
  have chart (j : ι) : (I.support : Set X)ᶜ ∩ ((U j).1 : Set X) =
      (X.basicOpen (s j) : Set X) := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      exact (localEq j x hx).mp h
    · intro h
      obtain ⟨hx,_⟩ := (X.mem_basicOpen'' (s j) x).mp h
      exact ⟨(localEq j x hx).mpr h,hx⟩
  refine ⟨?_,chart,?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨j,hx⟩ := cover x
      exact Set.mem_iUnion.mpr ⟨j,(localEq j x hx).mp h⟩
    · intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      rw [← chart j] at hj
      exact hj.1
  · intro j k
    rw [← chart j, ← chart k, Set.inter_assoc, Set.inter_assoc,
      Set.inter_comm ((U j).1 : Set X) ((U k).1 : Set X)]
end Cartier473
