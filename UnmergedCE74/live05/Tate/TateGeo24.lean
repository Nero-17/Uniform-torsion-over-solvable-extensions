import TateGeo13
import TateGeo20

namespace Q473Plus
open Q473.Main Q473.Fields Q473Plus.Cad.Fiber7

noncomputable def residueMap24 {K L : Type} [Field K] [Field L]
    (E : IntermediateField K (AlgebraicClosure K)) (e : L ≃+* E)
    (c : AlgebraicClosure L ≃+* AlgebraicClosure E)
    (sq : ∀ x, c (algebraMap L (AlgebraicClosure L) x) =
      algebraMap E (AlgebraicClosure E) (e x)) :
    Gal L →* E.fixingSubgroup :=
  (Classical.choose (residueRestriction13 E)).comp (geo20Gal e c sq).toMonoidHom

theorem residueMap24_surj {K L : Type} [Field K] [Field L]
    (E : IntermediateField K (AlgebraicClosure K)) (e : L ≃+* E)
    (c : AlgebraicClosure L ≃+* AlgebraicClosure E)
    (sq : ∀ x, c (algebraMap L (AlgebraicClosure L) x) =
      algebraMap E (AlgebraicClosure E) (e x)) :
    Function.Surjective (residueMap24 E e c sq) :=
  (Classical.choose_spec (residueRestriction13 E)).comp (geo20Gal e c sq).surjective

variable {p g d : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
local notation "GL24" => Matrix.GeneralLinearGroup I ℤ_[p]

theorem residueSpecializedImages24
    (σ : ∀ i : Member g d, Gal i.K →* GL24)
    (S : Set (Subgroup GL24)) (fin : S.Finite)
    (fibres : ∀ i, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL24,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : i.K ≃+* E) (c : AlgebraicClosure i.K ≃+* AlgebraicClosure E)
            (sq : ∀ x, c (algebraMap i.K (AlgebraicClosure i.K) x) =
              algebraMap E (AlgebraicClosure E) (e x)) (a : GL24),
            ∀ u, a * σ i u = ρ (residueMap24 E e c sq u).val * a) :
    ∃ R : Set (Subgroup GL24), R.Finite ∧
      ∀ i, ∃ a : GL24, ((MulAut.conj a).toMonoidHom.comp (σ i)).range ∈ R := by
  apply residueSpecializedImages13 σ S fin
  intro i
  obtain ⟨K, k, nf, E, fd, deg, ρ, cont, mem, e, c, sq, a, inter⟩ := fibres i
  exact ⟨K, k, nf, E, fd, deg, ρ, cont, mem, residueMap24 E e c sq, a,
    residueMap24_surj E e c sq, inter⟩

end Q473Plus
