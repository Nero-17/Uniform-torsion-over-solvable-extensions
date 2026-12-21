import TateGeo9
import Q473Plus.SpecializedImages

namespace Q473Plus
open Q473.Main Q473.Fields

variable {p g d : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
local notation "GL13" => Matrix.GeneralLinearGroup I ℤ_[p]

theorem residueSpecializedImages13
    (σ : ∀ i : Member g d, Gal i.K →* GL13)
    (S : Set (Subgroup GL13)) (fin : S.Finite)
    (fibres : ∀ i, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL13,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : Gal i.K →* E.fixingSubgroup) (a : GL13),
            Function.Surjective e ∧ ∀ u, a * σ i u = ρ (e u).val * a) :
    ∃ R : Set (Subgroup GL13), R.Finite ∧
      ∀ i, ∃ a : GL13, ((MulAut.conj a).toMonoidHom.comp (σ i)).range ∈ R := by
  let C := {H ∈ S | ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H)}
  apply specialized_images σ C (fin.subset fun _ h => h.1) (fun _ h => h.2)
  intro i
  obtain ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e, a, sur, inter⟩ := fibres i
  refine ⟨ρ.range, ⟨mem, (galoisImageGenerators9 ρ cont).2⟩, K, k, nf, E,
    fd, deg, ρ.rangeRestrict, ρ.rangeRestrict_surjective, ?_, a, ?_⟩
  · exact cont.subtype_mk (fun u => ⟨u, rfl⟩)
  · have he (u : Gal i.K) :
        ((MulAut.conj a).toMonoidHom.comp (σ i)) u = ρ (e u).val := by
      change a * σ i u * a⁻¹ = _
      rw [inter u, mul_inv_cancel_right]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(e u).val, (e u).property, (he u).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu⟩ := sur ⟨v, hv⟩
      exact ⟨u, (he u).trans (congrArg (fun z : E.fixingSubgroup => ρ z.val) hu)⟩

theorem residueRestriction13 {K : Type} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) :
    ∃ f : Gal E →* E.fixingSubgroup, Function.Surjective f := by
  letI : IsAlgClosure E (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top E⟩⟩
  let e := IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure K)
  let f : Gal E →* (AlgebraicClosure K ≃ₐ[E] AlgebraicClosure K) :=
    { toFun := fun σ => e.symm.trans (σ.trans e)
      map_one' := by
        ext x
        exact e.apply_symm_apply x
      map_mul' := by
        intro σ τ
        ext x
        change e (σ.toAlgHom (τ.toAlgHom (e.symm x))) = e (σ.toAlgHom (e.symm (e (τ.toAlgHom (e.symm x)))))
        rw [e.symm_apply_apply] }
  have hs : Function.Surjective f := by
    intro u
    refine ⟨e.trans (u.trans e.symm), ?_⟩
    ext x
    change e (e.symm (u (e (e.symm x)))) = u x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨E.fixingSubgroupEquiv.symm.toMonoidHom.comp f,
    E.fixingSubgroupEquiv.symm.surjective.comp hs⟩

end Q473Plus



