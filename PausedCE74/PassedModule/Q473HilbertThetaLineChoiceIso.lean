import Q473HilbertEmbeddedPivot
namespace Q473Plus.Effect.Payload
open CategoryTheory

def thetaLineIsoSetoid473 (C : Type*) [Category C] : Setoid C where
  r A B := Nonempty (A ≅ B)
  iseqv := {
    refl := fun A => ⟨Iso.refl A⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

theorem thetaLineChoiceIso473 {C : Type*} [Category C]
    {Pic P : Type*} [AddCommGroup Pic] [AddCommGroup P]
    (classes : Quotient (thetaLineIsoSetoid473 C) ≃ Pic)
    (theta other : Pic) (invPull : Pic →+ Pic) (polarization : Pic →+ P)
    (symmTheta : invPull theta = theta) (symmOther : invPull other = other)
    (same : polarization other = polarization theta)
    (picZero : ∀ t, polarization t = 0 → invPull t = -t)
    (N : ℕ) (first second globalFibre : C)
    (firstClass : classes (Quotient.mk (thetaLineIsoSetoid473 C) first) = (2*N) • theta)
    (secondClass : classes (Quotient.mk (thetaLineIsoSetoid473 C) second) = (2*N) • other)
    (constant : Pic) (trivialConstant : constant = 0)
    (diagonal : classes (Quotient.mk (thetaLineIsoSetoid473 C) globalFibre) =
      N • ((4 : ℕ) • theta - (2 : ℕ) • theta + constant)) :
    Nonempty (first ≅ second) ∧ Nonempty (globalFibre ≅ second) := by
  have neg := picZero (other - theta) (by rw [map_sub, same, sub_self])
  rw [map_sub, symmOther, symmTheta] at neg
  have torsion : (2 : ℕ) • (other - theta) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp neg
  have equal : (2*N) • other = (2*N) • theta := by
    apply sub_eq_zero.mp
    rw [← smul_sub, Nat.mul_comm, mul_smul, torsion, smul_zero]
  have iso : Nonempty (first ≅ second) := by
    apply @Quotient.exact C (thetaLineIsoSetoid473 C) first second
    apply classes.injective
    rw [firstClass, secondClass, equal]
  refine ⟨iso, ?_⟩
  apply @Quotient.exact C (thetaLineIsoSetoid473 C) globalFibre second
  apply classes.injective
  have twice : (4 : ℕ) • theta - (2 : ℕ) • theta = (2 : ℕ) • theta := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, add_smul, add_sub_cancel_right]
  rw [diagonal, trivialConstant, add_zero, twice, secondClass, equal, Nat.mul_comm 2 N, mul_smul]
#print axioms thetaLineChoiceIso473
end Q473Plus.Effect.Payload
