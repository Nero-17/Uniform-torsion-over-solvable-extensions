import TateGeo24
import TateGeo19

namespace Q473Plus
open Q473.Main Q473.Fields Q473Plus.Cad.LevelThree

noncomputable def closure26 {K : Type} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) :
    AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K := by
  letI : IsAlgClosure E (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top E⟩⟩
  exact IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure K)

noncomputable def restriction26 {K : Type} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) :
    Gal E →* E.fixingSubgroup := by
  let c := closure26 E
  let f : Gal E →* (AlgebraicClosure K ≃ₐ[E] AlgebraicClosure K) :=
    { toFun := fun σ => c.symm.trans (σ.trans c)
      map_one' := by
        apply AlgEquiv.ext
        intro x
        exact c.apply_symm_apply x
      map_mul' := by
        intro σ τ
        apply AlgEquiv.ext
        intro x
        let a : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
        let b : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := τ
        change c (a (b (c.symm x))) = c (a (c.symm (c (b (c.symm x)))))
        rw [c.symm_apply_apply] }
  exact E.fixingSubgroupEquiv.symm.toMonoidHom.comp f

theorem restriction26_surj {K : Type} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) :
    Function.Surjective (restriction26 E) := by
  intro v
  let c := closure26 E
  let u := E.fixingSubgroupEquiv v
  refine ⟨c.trans (u.trans c.symm), ?_⟩
  apply E.fixingSubgroupEquiv.injective
  change E.fixingSubgroupEquiv (E.fixingSubgroupEquiv.symm
    (c.symm.trans ((c.trans (u.trans c.symm)).trans c))) = u
  rw [MulEquiv.apply_symm_apply]
  apply AlgEquiv.ext
  intro x
  change c (c.symm (u (c (c.symm x)))) = u x
  rw [c.apply_symm_apply, c.apply_symm_apply]

variable {p g d : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
local notation "GL26" => Matrix.GeneralLinearGroup I ℤ_[p]

theorem residueSpecializedImages26
    (σ : ∀ i : Member g d, Gal i.K →* GL26)
    (S : Set (Subgroup GL26)) (fin : S.Finite)
    (fibres : ∀ i, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL26,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : i.K ≃+* E) (a : GL26),
            ∀ u, a * σ i u = ρ (restriction26 E (gal20 e u)).val * a) :
    ∃ R : Set (Subgroup GL26), R.Finite ∧
      ∀ i, ∃ a : GL26, ((MulAut.conj a).toMonoidHom.comp (σ i)).range ∈ R := by
  apply residueSpecializedImages13 σ S fin
  intro i
  obtain ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e, a, inter⟩ := fibres i
  exact ⟨K, k, nf, E, fd, deg, ρ, cont, mem,
    (restriction26 E).comp (gal20 e).toMonoidHom, a,
    (restriction26_surj E).comp (gal20 e).surjective, inter⟩

end Q473Plus


