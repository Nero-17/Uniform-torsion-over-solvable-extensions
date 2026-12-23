import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

namespace Q473.CE74.AffineResidue2993

variable {C R K : Type*} [Field C] [CommRing R] [Field K]
    [Algebra C R] [Algebra C K]

theorem factor (f : R →ₐ[C] K) :
    let I := RingHom.ker f
    letI : I.IsPrime := RingHom.ker_isPrime f
    ∃ j : I.ResidueField →ₐ[C] K,
      Function.Injective (algebraMap C I.ResidueField) ∧
      Function.Injective j ∧
      j.comp (IsScalarTower.toAlgHom C R I.ResidueField) = f ∧
      ∀ c : C, j (algebraMap C I.ResidueField c) = algebraMap C K c := by
  let I := RingHom.ker f
  letI : I.IsPrime := RingHom.ker_isPrime f
  have units : I.primeCompl ≤ (IsUnit.submonoid K).comap f := by
    intro x hx
    change IsUnit (f x)
    apply isUnit_iff_ne_zero.mpr
    exact fun h => hx (RingHom.mem_ker.mpr h)
  let j := Ideal.ResidueField.liftₐ I f le_rfl units
  exact ⟨j, (algebraMap C I.ResidueField).injective, j.injective,
    Ideal.ResidueField.liftₐ_comp_toAlgHom I f le_rfl units, j.commutes⟩

end Q473.CE74.AffineResidue2993
