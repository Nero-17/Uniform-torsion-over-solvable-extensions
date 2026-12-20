import Q473Plus.Effect.ScalePrimitive
namespace Q473Plus.Effect.RelativeConstants
open IntermediateField Polynomial
variable {A S K L : Type} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra A S] [Module.Finite A S] [Algebra A K] [IsFractionRing A K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L]

theorem primitive_denom
    (comm : (algebraMap S L).comp (algebraMap A S) = (algebraMap K L).comp (algebraMap A K))
    (s : S) (hs : K⟮algebraMap S L s⟯ = ⊤) (x : S) :
    ∃ a : A, a ≠ 0 ∧ algebraMap A S a * x ∈ Algebra.adjoin A {s} := by
  let : Algebra A L := ((algebraMap S L).comp (algebraMap A S)).toAlgebra
  have st : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq' rfl
  have kt : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' comm
  let i := IsScalarTower.toAlgHom A S L
  have alg : IsAlgebraic K (algebraMap S L s) :=
    ((Algebra.IsIntegral.isIntegral (R := A) s).map i).tower_top.isAlgebraic
  have hx : algebraMap S L x ∈ Algebra.adjoin K {algebraMap S L s} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alg,hs]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
  obtain ⟨p,hp⟩ := hx
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  let q := IsLocalization.integerNormalization (nonZeroDivisors A) p
  have hq : aeval (algebraMap S L s) q = a • aeval (algebraMap S L s) p := by
    simpa [AlgHom.map_smul_of_tower,q] using congr(aeval (algebraMap S L s) $he)
  refine ⟨a,nonZeroDivisors.ne_zero ha,q,?_⟩
  apply (IsFractionRing.injective S L)
  change i (aeval s q) = i _
  rw [← Polynomial.aeval_algHom_apply, map_mul, i.commutes]
  change aeval (algebraMap S L s) p = algebraMap S L x at hp
  rw [hp,Algebra.smul_def] at hq
  exact hq
#print axioms primitive_denom
end Q473Plus.Effect.RelativeConstants
