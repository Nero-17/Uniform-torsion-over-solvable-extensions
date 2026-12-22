import ExactJoinLie19Common
import ExactJoinLie19Residue

namespace Q473Plus.Lie.Grid
open Greenberg IsLocalRing MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option maxHeartbeats 1200000 in
theorem generic_minors (σ : Type) [Fintype σ] [DecidableEq σ] : GenericMinors σ := by
  intro F hp
  let f := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  let P := rational f F
  letI : P.IsPrime := hp
  let B := Localization.AtPrime P
  let g := algebraMap (MvPolynomial σ ℚ) B
  let a : F → MvPolynomial σ ℤ := fun x => x.val
  letI : Algebra.FormallySmooth ℚ B := polynomial_local_formallySmooth P
  letI : Algebra.EssFiniteType ℚ (ResidueField B) := polynomial_residue_essFiniteType P
  have hP : P.map g = maximalIdeal B :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P B
  have he : Ideal.span (Set.range (g.comp f ∘ a)) = maximalIdeal B := by
    rw [← hP]
    change _ = (Ideal.span (f '' (F : Set (MvPolynomial σ ℤ)))).map g
    rw [Ideal.map_span,Set.image_image]
    congr 1
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨n,c,b,hj,hl⟩ := choose_local_rows B (IsNoetherian.noetherian _) a
    (g.comp f) rfl he
  refine generic_of_localized F (List.ofFn (a ∘ c)) (List.ofFn b) ?_ P rfl ?_ ?_
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (c i).property
  · intro h
    apply hj
    rw [← hP]
    exact Ideal.mem_map_of_mem g h
  · rw [hP]
    apply hl.trans
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.mem_map_of_mem g
    apply Ideal.subset_span
    exact ⟨a (c i),List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),rfl⟩

end Q473Plus.Lie.Grid
