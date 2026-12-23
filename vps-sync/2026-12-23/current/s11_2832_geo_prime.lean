import Mathlib

namespace Q473.GeoPrime2832
open AlgebraicGeometry CategoryTheory MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {n : ℕ}

theorem relevant_coord (p : Proj (homogeneousSubmodule (Fin (n+1)) k)) :
    ∃ b, X b ∉ p.asHomogeneousIdeal.toIdeal := by
  let A := homogeneousSubmodule (Fin (n+1)) k
  let coords : Fin (n+1) → MvPolynomial (Fin (n+1)) k := X
  have cover : (⨆ b, Proj.basicOpen A (coords b)) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top' A coords
    · exact fun i => ⟨1, isHomogeneous_X k i⟩
    · apply top_unique
      intro f hfTop
      clear hfTop
      induction f using MvPolynomial.induction_on with
      | C c =>
        let w : ↥(A 0) := ⟨C c, isHomogeneous_C (σ := Fin (n+1)) c⟩
        exact (Algebra.adjoin (↥(A 0)) (Set.range coords)).algebraMap_mem w
      | add f g hf hg => exact add_mem hf hg
      | mul_X f i hf =>
        exact mul_mem hf (Algebra.subset_adjoin (show coords i ∈ Set.range coords from ⟨i, rfl⟩))
  have hp : p ∈ ⨆ b, Proj.basicOpen A (coords b) := by rw [cover]; trivial
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  exact ⟨b, hb⟩

variable {S : Scheme.{0}} [IsIntegral S]
  (i : S ⟶ Proj (homogeneousSubmodule (Fin (n+1)) k)) [hi : IsClosedImmersion i]
include hi

/-- The first three properties and the ideal, together with n, are the constructor arguments
of the original ProjVariety. The final equivalence identifies the ideal. -/
theorem prime_presentation :
    ∃ I : Ideal (MvPolynomial (Fin (n+1)) k),
      I.IsPrime ∧ (∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I) ∧
      (∃ b, X b ∉ I) ∧
      (∀ f, f ∈ I ↔ ∀ s : S, f ∈ (i s).asHomogeneousIdeal.toIdeal) := by
  let p := i (genericPoint S)
  refine ⟨p.asHomogeneousIdeal.toIdeal, p.isPrime, ?_, relevant_coord p, ?_⟩
  · intro f hf d
    exact homogeneousComponent_mem_of_mem p.asHomogeneousIdeal.isHomogeneous hf d
  · intro f
    refine ⟨fun hf s => ?_, fun h => h (genericPoint S)⟩
    have cl : closure (Set.range i) = closure ({p} : Set (Proj (homogeneousSubmodule (Fin (n+1)) k))) := by
      simpa only [Set.image_univ] using ((genericPoint_spec S).image i.continuous).def.symm
    have hs : i s ∈ closure ({p} : Set (Proj (homogeneousSubmodule (Fin (n+1)) k))) := by
      rw [← cl]
      exact subset_closure ⟨s, rfl⟩
    have le : p.asHomogeneousIdeal.toIdeal ≤ (i s).asHomogeneousIdeal.toIdeal := (ProjectiveSpectrum.le_iff_mem_closure
      (𝒜 := homogeneousSubmodule (Fin (n+1)) k) p (i s)).mpr hs
    exact le hf

/-- Local copy of the coordinate presentation used in Chart2828. -/
structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

theorem assemble :
    ∃ (I : Ideal (MvPolynomial (Fin (n+1)) k)) (h : I.IsPrime)
      (hom : ∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I) (rel : ∃ b, X b ∉ I),
      (∀ f, f ∈ I ↔ ∀ s : S, f ∈ (i s).asHomogeneousIdeal.toIdeal) ∧
      ∃ V : ProjVariety k, V = @ProjVariety.mk k _ n I h hom rel := by
  obtain ⟨I, h, hom, rel, van⟩ := prime_presentation i
  exact ⟨I, h, hom, rel, van, _, rfl⟩

end Q473.GeoPrime2832
