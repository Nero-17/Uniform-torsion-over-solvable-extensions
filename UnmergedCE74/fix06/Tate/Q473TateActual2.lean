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

noncomputable def reductionModule {X : Type*} (e : X ≃ T) :
    letI := e.addCommGroup
    Module (ZMod 3) X := by
  letI := e.addCommGroup
  have add (x y : X) : e (x + y) = e x + e y := e.apply_symm_apply _
  have zero : e 0 = 0 := e.apply_symm_apply _
  letI : SMul (ZMod 3) X := ⟨fun a x => e.symm (a • e x)⟩
  have act (a : ZMod 3) (x : X) : e (a • x) = a • e x := e.apply_symm_apply _
  exact {
    smul := fun a x => e.symm (a • e x)
    one_smul := fun x => e.injective (by rw [act, one_smul])
    mul_smul := fun a b x => e.injective (by rw [act, act, act, mul_smul])
    smul_zero := fun a => e.injective (by rw [act, zero, smul_zero])
    smul_add := fun a x y => e.injective (by rw [act, add, add, act, act, smul_add])
    add_smul := fun a b x => e.injective (by rw [act, add, act, act, add_smul])
    zero_smul := fun x => e.injective (by rw [act, zero_smul, zero]) }

theorem linearMarkedReduction {g : ℕ} (m : Marking g T) :
    let e := reductionEquiv r hk hs
    letI := e.addCommGroup
    letI := reductionModule e
    ∃ F : Quotient (tripleRelation Λ) ≃ₗ[ZMod 3] Standard g,
      F.toEquiv = markedFiberEquiv r hk hs m ∧
      (∀ x : Λ, m (F (Quotient.mk (tripleRelation Λ) x)) = r x) ∧
      (∀ x y : Λ, Quotient.mk (tripleRelation Λ) (x + y) =
        Quotient.mk (tripleRelation Λ) x + Quotient.mk (tripleRelation Λ) y) := by
  let e := reductionEquiv r hk hs
  letI := e.addCommGroup
  letI := reductionModule e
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


