import TowerCad20Ratio
import TowerCad20Projective

namespace Q473Plus.Cad
open MvPolynomial

variable {k ι : Type} [Field k]

theorem chart_function_of_nondensity
    (I : Ideal (MvPolynomial ι k)) [I.IsPrime]
    (i : ι) (hi : X i ∉ I)
    (nd : ∃ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ I ∧
      ∀ v : ι → k, (v ≠ 0 ∧ ∀ f ∈ I, aeval v f = 0) → aeval v G = 0)
    (K : IntermediateField k (FractionRing (MvPolynomial ι k ⧸ I)))
    (hx : ∀ j, algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I (X j)) /
      algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I (X i)) ∈ K) :
    ∃ (G : MvPolynomial ι k) (e : ℕ) (f : K), G.IsHomogeneous e ∧ f ≠ 0 ∧
      f.val = algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I G) /
      (algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I (X i))) ^ e ∧
      ∀ v : ι → k, v i ≠ 0 → (∀ p ∈ I, aeval v p = 0) →
        aeval v G / (v i)^e = 0 := by
  let A := MvPolynomial ι k ⧸ I
  let F := FractionRing (MvPolynomial ι k ⧸ I)
  let x : ι → F := fun j => algebraMap A F (Ideal.Quotient.mk I (X j))
  have ev (p : MvPolynomial ι k) :
      aeval x p = algebraMap A F (Ideal.Quotient.mk I p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k A F]
      rfl
    | add p q hp hq =>
      rw [map_add, hp, hq]
      exact (map_add ((algebraMap A F).comp (Ideal.Quotient.mk I)) p q).symm
    | mul_X p j hp =>
      rw [map_mul, hp, aeval_X]
      exact (map_mul ((algebraMap A F).comp (Ideal.Quotient.mk I)) p (X j)).symm
  obtain ⟨G,e,hdeg,hne,hv⟩ := chart_vanishing_ratio I i hi nd
  have hm := homogeneous_ratio_mem K x i hx G hdeg
  rw [ev] at hm
  refine ⟨G,e,⟨_,hm⟩,hdeg,?_,rfl,hv⟩
  intro he
  exact hne (congrArg Subtype.val he)

end Q473Plus.Cad
