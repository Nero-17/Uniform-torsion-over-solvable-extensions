import Q473TateDescent1
import Q473TateDescent2
import Mathlib.Algebra.Module.TransferInstance

namespace Q473Plus.Cad.LevelThree

variable {Λ T : Type*} [AddCommGroup Λ] [AddCommGroup T] [Module (ZMod 3) T]
  (r : Λ →+ T) (hk : ∀ x, r x = 0 ↔ ∃ y : Λ, x = (3 : ℕ) • y)
  (hs : Function.Surjective r)

/-- Transport along reduction before selecting a marking. -/
noncomputable def reductionEquiv (r : Λ →+ T) (hk : ∀ x, r x = 0 ↔ ∃ y : Λ, x = (3 : ℕ) • y) (hs : Function.Surjective r) :
    Quotient (tripleRelation Λ) ≃ T :=
  Equiv.ofBijective (tripleReduction r hk) (tripleBijective r hk hs)

theorem linearMarkedReduction {g : ℕ} (m : Marking g T) :
    let e := reductionEquiv r hk hs
    letI := e.addCommGroup
    letI := e.module (ZMod 3)
    ∃ F : Quotient (tripleRelation Λ) ≃ₗ[ZMod 3] Standard g,
      F.toEquiv = markedFiberEquiv r hk hs m ∧
      (∀ x : Λ, m (F (Quotient.mk (tripleRelation Λ) x)) = r x) ∧
      (∀ x y : Λ, Quotient.mk (tripleRelation Λ) (x + y) =
        Quotient.mk (tripleRelation Λ) x + Quotient.mk (tripleRelation Λ) y) := by
  let e := reductionEquiv r hk hs
  letI := e.addCommGroup
  letI := e.module (ZMod 3)
  let E : Quotient (tripleRelation Λ) ≃ₗ[ZMod 3] T :=
    { toEquiv := e
      map_add' := by
        intro x y
        change e (e.symm (e x + e y)) = e x + e y
        exact e.apply_symm_apply _
      map_smul' := by
        intro a x
        change e (e.symm (a • e x)) = a • e x
        exact e.apply_symm_apply _ }
  refine ⟨E.trans m.symm, rfl, ?_, ?_⟩
  · intro x
    exact m.apply_symm_apply (r x)
  · intro x y
    apply E.injective
    rw [map_add]
    exact map_add r x y

end Q473Plus.Cad.LevelThree

