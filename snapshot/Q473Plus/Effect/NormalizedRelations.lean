import Q473Plus.Effect.PatchCongruent
import Q473Plus.Effect.GeometricLive
import Q473Plus.Effect.HomogenizePatch
import Q473Plus.Effect.Rotate
import Q473Plus.Effect.PointRadical
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (E : List (Formula K (Fin n))) (i : Fin n)

theorem normalized_member
    (hom : ∀ p ∈ E, ∃ d, (p.poly id).IsHomogeneous d)
    (red : (equationIdeal E).IsRadical)
    (p : Formula K (Fin n))
    (hz : ∀ y : Fin n → Ω, y i = 1 → (∀ u ∈ E, chartExpression y u = 0) →
      chartExpression y p = 0) :
    p.poly id ∈ equationIdeal (normalizedPatches E i) := by
  have cone : X i * patchForm (X (R := K)) i p ∈ equationIdeal E := by
    rw [← red.radical,← vanishingIdeal_zeroLocus_eq_radical (K := Ω) (equationIdeal E)]
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    rw [map_mul,aeval_X]
    by_cases h : y i = 0
    · rw [h,zero_mul]
    have he (u) (hu : u ∈ E) : chartExpression (fun j => y j / y i) u = 0 := by
      obtain ⟨d,hd⟩ := hom u hu
      rw [← expression_aeval]
      apply (homogeneous_ratio_zero (algebraMap K Ω) y i h hd).mpr
      exact (mem_zeroLocus_iff.mp hy) _ (Ideal.subset_span ⟨u,hu,rfl⟩)
    have hn : aeval (R := K) y (X i) ≠ 0 := by rwa [aeval_X]
    rw [patch_value _ _ (aeval y) hn]
    simp only [aeval_X,hz _ (div_self h) he,zero_mul,mul_zero]
  have le : equationIdeal E ≤ equationIdeal (normalizedPatches E i) :=
    Ideal.span_mono (Set.image_mono (fun _ hu => List.mem_cons_of_mem _ hu))
  have hi : X i - 1 ∈ equationIdeal (normalizedPatches E i) := by
    have h := (show (Formula.sub (.var i) (.coeff (1 : K))).poly id ∈
        equationIdeal (normalizedPatches E i) from
      Ideal.subset_span ⟨_,List.mem_cons_self, rfl⟩)
    simpa only [Formula.poly,id_eq,map_one] using h
  have h := (equationIdeal (normalizedPatches E i)).sub_mem (le cone)
    (patch_congruent i p _ hi)
  simpa using h

theorem normalized_relations [IsReduced R] [Algebra.FiniteType K R]
    (hom : ∀ p ∈ E, ∃ d, (p.poly id).IsHomogeneous d)
    (red : (equationIdeal E).IsRadical) (x : Fin n → R)
    (points : ∀ y : Fin n → Ω, (∃ f : R →ₐ[K] Ω, ∀ j, f (x j) = y j) ↔
      y i = 1 ∧ ∀ u ∈ E, chartExpression y u = 0) :
    relations x (normalizedPatches E i) := by
  apply le_antisymm
  · intro q hq
    obtain ⟨p,rfl⟩ := formula_surj q
    have hp : chartExpression x p = 0 :=
      (expression_aeval x p).symm.trans (RingHom.mem_ker.mp hq)
    apply normalized_member Ω E i hom red
    intro y hy he
    obtain ⟨f,hf⟩ := (points y).mpr ⟨hy,he⟩
    rw [← show (fun j => f (x j)) = y from funext hf,← expression_map f x,hp,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    apply RingHom.mem_ker.mpr
    change aeval x (u.poly id) = 0
    rw [expression_aeval]
    apply affine_separates (K := K) Ω
    intro f
    rw [expression_map]
    obtain ⟨one,v⟩ := (points (fun j => f (x j))).mp ⟨f,fun _ => rfl⟩
    rcases List.mem_cons.mp hu with rfl|h
    · simp only [chartExpression,one,map_one,sub_self]
    · exact v u h
end Q473Plus.Effect.Payload
