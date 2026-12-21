import SupportAtlas172
import MainIdealNeighborhood99
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem mainOffWitness101 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((d.ker ^ (2*N)).support : Set X)) →
    (∀ C ∈ irreducibleComponents X, ∃ x ∈ C, ∃ j, ∃ hx : x ∈ (U j).1,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        ((X.presheaf.germ (U j).1 x hx).hom (chart_eval24 i j H)) ≠ 0) := by
  intro U H power avoid C hC
  obtain ⟨x,hx,off⟩ := Set.not_subset.mp (avoid C hC)
  have cover : ∀ y : X, ∃ j, y ∈ (U j).1 := by
    intro y
    obtain ⟨j,hj⟩ := standard_cover09 S (i y)
    exact ⟨j,hj⟩
  have h : x ∈ ((d.ker ^ (2*N)).support : Set X)ᶜ := off
  have he := (supportAtlas172 (d.ker ^ (2*N)) U (fun j => chart_eval24 i j H) cover power).1
  rw [he] at h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  obtain ⟨hm,unit⟩ := (X.mem_basicOpen'' (chart_eval24 i j H) x).mp hj
  refine ⟨x,hx,j,hm,?_⟩
  intro hz
  exact (Ideal.Quotient.eq_zero_iff_mem.mp hz) unit
#print axioms mainOffWitness101
end Cartier473
