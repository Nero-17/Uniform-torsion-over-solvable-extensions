import Q473Plus.Effect.CoefficientGeometric
import Q473Plus.Effect.FixedCanonicalExists
import Q473Plus.Effect.RankMatches
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
open UniformBombieriLang.BirationalTypes
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [CharZero k]
  (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π] [IsProper π] [X.IsSeparated]
  (refs : SchemeReferences)
  (proj : ∃ (r : ℕ) (g : X ⟶ projective (Fin (r+1))), IsClosedImmersion (prod.lift π g))
  {I : Type} [Finite I] (U : I → X.Opens) (aff : ∀ i, IsAffineOpen (U i)) (cov : iSup U = ⊤)
  (schnell : schnellOnModel π)
  {d : ℕ} (bundles : ∀ n m : Fin d → ℕ, ∃ M, cotangentFrames π n m M)
  {dim : ℕ} (hd : 0 < dim) (dimension : topologicalKrullDim X = dim)
include refs proj aff cov schnell bundles hd dimension
set_option maxHeartbeats 2200000
theorem product_ratio_on_model :
    letI := baseField π
    ∀ F : Fin d → IntermediateField k X.functionField,
    (∀ i, GeneralType k (F i)) → iSup F = ⊤ →
    ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim := by
  let _ := baseField π
  intro F gt all
  have rank := rank_matches π dim dimension
  have alg : ¬ Algebra.IsAlgebraic k X.functionField := by
    intro h
    have hz := trdeg_eq_zero_iff.mpr h
    rw [function_field_trdeg π, ← rank] at hz
    exact hd.ne' (by exact_mod_cast hz)
  obtain ⟨L,can⟩ := fixed_canonical_exists π
  obtain ⟨n,m,x,c,hm,hn,h0,h1,ha⟩ := product_line F gt all
  obtain ⟨M,frames⟩ := bundles n m
  have big := frame_image π refs U aff cov L can n m M frames x c hn h0 h1 ha
  obtain ⟨D,hD,h⟩ := schnell inferInstance inferInstance proj d n m M
    (positive_word n m x hm ha alg) frames big
  exact ⟨D,hD,h.trans (congrArg _ rank.symm)⟩

theorem coefficient_ratio_on_model [IsAlgClosed k] {J R : Type} [Field R]
    (ι : R →+* k) (a : Fin d → k) (E : Set (MvPolynomial J R)) :
    letI := baseField π
    ∀ (_ : ∀ y : algebraPoints (MvPolynomial.map ι '' E) X.functionField,
      GeneralType k (IntermediateField.adjoin k (Set.range y.val)))
    (z : J × Fin d → X.functionField),
    MvPolynomial.eval₂ ((algebraMap k X.functionField).comp ι) (Sum.elim (algebraMap k X.functionField ∘ a) z)
      (separableOpen R J d) ≠ 0 →
    (∀ F ∈ E, ∀ i : Fin d,
      MvPolynomial.eval₂ ((algebraMap k X.functionField).comp ι) (Sum.elim (algebraMap k X.functionField ∘ a) z)
        ((universalResidue d F).coeff i.val) = 0) →
    IntermediateField.adjoin k (Set.range z) = ⊤ →
    ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim := by
  let _ := baseField π
  intro gt z ho eq gen
  obtain ⟨F,ht,all⟩ := fibre_projections a _ gt z (by
    rw [← open_base_change ι J d, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact ho) (by
    rintro _ ⟨f,hf,rfl⟩ i
    rw [← universalResidue_baseChange, Polynomial.coeff_map,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact eq f hf i)
  obtain ⟨G,hg,top⟩ := transport_product F ht all
    ((IntermediateField.equivOfEq gen).trans IntermediateField.topEquiv)
  exact product_ratio_on_model π refs proj U aff cov schnell bundles hd dimension G hg top
#print axioms product_ratio_on_model
#print axioms coefficient_ratio_on_model
end Q473Plus.Effect.Degree
