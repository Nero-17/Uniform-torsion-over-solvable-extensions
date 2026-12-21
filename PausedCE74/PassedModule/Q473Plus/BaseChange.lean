import Q473Plus.MatrixCoverFamily
import Q473Plus.BettiLocal
namespace Q473Plus
noncomputable section
variable (E K : Type) [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]

def residueEmbeddingPair :
    {w : (K →ₐ[E] AlgebraicClosure E) × (AlgebraicClosure K ≃+* AlgebraicClosure E) //
      ∀ z, w.2 (algebraMap K _ z) = w.1 z} := by
  let _ : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  let _ : Algebra.IsAlgebraic E (AlgebraicClosure K) := Algebra.IsAlgebraic.trans E K _
  let _ : IsAlgClosure E (AlgebraicClosure K) := by constructor <;> infer_instance
  let e := IsAlgClosure.equiv E (AlgebraicClosure K) (AlgebraicClosure E)
  exact ⟨⟨e.toAlgHom.comp (IsScalarTower.toAlgHom E K _),e.toRingEquiv⟩,fun _ => rfl⟩

def residueRestriction :
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →*
      (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := by
  let e := (residueEmbeddingPair E K).val.2
  let f := (residueEmbeddingPair E K).val.1
  have he (z : K) : e (algebraMap K _ z) = f z := (residueEmbeddingPair E K).property z
  let r := fun s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K =>
    (show AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E from
      { e.symm.trans (s.toRingEquiv.trans e) with
        commutes' := by
          intro a
          change e (s (e.symm (algebraMap E _ a))) = _
          rw [← f.commutes,← he,e.symm_apply_apply,s.commutes] })
  refine ⟨⟨r,?_⟩,?_⟩
  · ext z
    exact e.apply_symm_apply z
  · intro a b
    ext z
    change e (a (b (e.symm z))) = e (a (e.symm (e (b (e.symm z)))))
    rw [e.symm_apply_apply]


theorem residueRestriction_unique (s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (v : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
    (comm : ∀ z, (residueEmbeddingPair E K).val.2 (s z) = v ((residueEmbeddingPair E K).val.2 z)) :
    residueRestriction E K s = v := by
  let e := (residueEmbeddingPair E K).val.2
  ext z
  change e (s (e.symm z)) = v z
  exact (comm (e.symm z)).trans (congrArg v (e.apply_symm_apply z))

end
end Q473Plus

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height
variable {g d : ℕ}

open Q473.PrimeBridge

theorem matrix_family_of_residue_restriction {p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → IntermediateField ℚ (AlgebraicClosure ℚ)) [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]))
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (bound : ∀ x, Module.finrank ℚ (k x) ≤ d)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x // Module.finrank ℚ (k x) = j.val} → C),
      Cad.MatrixCoverCharts p I cfg (fun x =>
        (Cad.configurationRep (k x.val) (residueEnumeration (k x.val) x.property)
          ((τ x.val).comp (residueTransport (k x.val) (residueClosure (k x.val))))).range) t K)
    (lift : ∀ i : Member g d, ∃ (x : X) (_ : Algebra (k x) i.K)
        (b : Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]),
        ∀ s, b * zarhinRep analytic i (dual i) s =
          τ x (residueRestriction (k x) i.K s) * b) :
    MatrixCoverFamily g d p analytic := by
  refine .family dual k (fun x => residueClosure (k x)) τ cont t ht K r hr
    (fun x => Module.finrank ℚ (k x)) bound ?_ ?_
  · intro j
    obtain ⟨I,C,di,fi,tc,nc,cfg,h⟩ := charts j
    exact ⟨I,C,di,fi,tc,nc,cfg,fun x => residueEnumeration (k x.val) x.property,h⟩
  · intro i
    obtain ⟨x,alg,b,h⟩ := lift i
    let w := residueEmbeddingPair (k x) i.K
    refine ⟨x,alg,w.val.1,w.val.2,b,w.property,?_⟩
    intro s v hv
    rw [← residueRestriction_unique (k x) i.K s v hv]
    exact h s
end Q473Plus
