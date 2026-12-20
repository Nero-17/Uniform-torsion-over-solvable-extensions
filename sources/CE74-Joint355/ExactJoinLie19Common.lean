import ExactJoinLie19Choose
import ExactJoinLie19Source
import ExactJoinLie19Span
import ExactJoinLie19Vectors

namespace Q473Plus.Lie.Grid
open Greenberg IsLocalRing MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option maxHeartbeats 800000 in
theorem choose_local_rows {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι]
    (B : Type) [CommRing B] [IsLocalRing B] [Algebra ℚ B]
    [Algebra (MvPolynomial σ ℚ) B] [IsScalarTower ℚ (MvPolynomial σ ℚ) B]
    [Algebra.FormallySmooth ℚ B] [Algebra.EssFiniteType ℚ (ResidueField B)]
    (fg : (maximalIdeal B).FG)
    (a : ι → MvPolynomial σ ℤ)
    (f : MvPolynomial σ ℤ →+* B)
    (hf : f = (algebraMap (MvPolynomial σ ℚ) B).comp
      (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)))
    (hh : Ideal.span (Set.range (f ∘ a)) = maximalIdeal B) :
    ∃ (n : ℕ) (c : Fin n → ι) (b : Fin n → σ),
      f (minorValue (List.ofFn (a ∘ c)) (List.ofFn b)) ∉ maximalIdeal B ∧
      maximalIdeal B ≤ Ideal.span (Set.range (f ∘ (a ∘ c))) := by
  have ha (i : ι) : f (a i) ∈ maximalIdeal B := by
    rw [← hh]
    exact Ideal.subset_span ⟨i,rfl⟩
  let v : ι → maximalIdeal B := fun i => ⟨f (a i),ha i⟩
  obtain ⟨w,hw⟩ := cotangent_vectors (σ := σ) B
  let φ := (residue B).comp f
  have he (i : ι) : (maximalIdeal B).toCotangent (v i) =
      ∑ j : σ, φ (pderiv j (a i)) • w j := by
    have hi := ha i
    unfold v φ
    subst f
    refine (hw (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) (a i)) hi).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    simp only [RingHom.comp_apply,algebraMap_pderiv_int_rat]
    exact (IsScalarTower.algebraMap_smul (ResidueField B) _ (w j)).symm
  obtain ⟨n,c,b,hdet,hspan⟩ := choose_minor φ a w
    (fun i => (maximalIdeal B).toCotangent (v i)) (span_toCotangent_eq_top v hh) he
  refine ⟨n,c,b,?_,?_⟩
  · intro hm
    apply hdet
    change f _ ∈ RingHom.ker (residue B)
    rw [IsLocalRing.ker_residue]
    exact hm
  · apply maximalIdeal_le_of_cotangent _ fg
    apply cotangent_lifts_of_span _ (v ∘ c) _ hspan
    intro i
    exact Ideal.subset_span ⟨i,rfl⟩

end Q473Plus.Lie.Grid
