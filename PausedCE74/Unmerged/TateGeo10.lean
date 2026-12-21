import TateGeo9
import Q473Plus.SpecializedImages

namespace Q473Plus
open Q473.Main Q473.Fields

variable {p g d : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
local notation "GL10" => Matrix.GeneralLinearGroup I ℤ_[p]

theorem residueSpecializedImages10
    (σ : ∀ i : Member g d, Gal i.K →* GL10)
    (S : Set (Subgroup GL10)) (fin : S.Finite)
    (fibres : ∀ i, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL10,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : Gal i.K ≃* E.fixingSubgroup) (a : GL10),
            ∀ u, a * σ i u = ρ (e u).val * a) :
    ∃ R : Set (Subgroup GL10), R.Finite ∧
      ∀ i, ∃ a : GL10, ((MulAut.conj a).toMonoidHom.comp (σ i)).range ∈ R := by
  let C := {H ∈ S | ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H)}
  apply specialized_images σ C (fin.subset fun _ h => h.1) (fun _ h => h.2)
  intro i
  obtain ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e, a, inter⟩ := fibres i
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
      obtain ⟨u, hu⟩ := e.surjective ⟨v, hv⟩
      refine ⟨u, ?_⟩
      rw [he u, hu]
      rfl

end Q473Plus
