import Q473Plus.Effect.OpenChart
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial Atlas
variable {X : Scheme.{0}} {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem smaller_patch (j : Spec (CommRingCat.of R) ⟶ X)
    {n : ℕ} (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (U : Set X) (op : IsOpen U) (meet : (j ⁻¹' U).Nonempty) :
    ∃ f : Formula K (Fin n), (patchOpen j (aeval x (f.poly id))).Nonempty ∧
      patchOpen j (aeval x (f.poly id)) ⊆ U := by
  obtain ⟨z,hz⟩ := meet
  have h : IsOpen (j ⁻¹' U : Set (PrimeSpectrum R)) := op.preimage j.continuous
  obtain ⟨_,⟨a,rfl⟩,ha,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp h z hz
  rw [Algebra.adjoin_range_eq_range_aeval] at full
  have mem : a ∈ (aeval (R := K) x).range := by rw [full]; trivial
  obtain ⟨p,rfl⟩ := mem
  obtain ⟨f,rfl⟩ := formula_surj p
  refine ⟨f,⟨j z,z,ha,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact sub hy

theorem encoded_subpatch {Code : Type} (V : Code → Set X) (valid : Code → Bool)
    (j : Spec (CommRingCat.of R) ⟶ X) (dense : DenseRange j)
    {n : ℕ} (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (encode : Formula K (Fin n) → Code)
    (read : ∀ f, V (encode f) = patchOpen j (aeval x (f.poly id)))
    (accept : ∀ f, (V (encode f)).Nonempty → valid (encode f) = true)
    (U : Set X) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ u, valid u = true ∧ V u ⊆ U := by
  obtain ⟨_,hu,z,rfl⟩ := dense.inter_open_nonempty _ op ne
  obtain ⟨f,hf,sub⟩ := smaller_patch j x full U op ⟨z,hu⟩
  refine ⟨encode f,accept f ?_,?_⟩
  · rw [read]; exact hf
  · rw [read]; exact sub
end Q473Plus.Effect.Payload
