import Mathlib

namespace Q473.MissingAtom2638

theorem missing_atom_ad {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsSemisimple K L] (D : LieIdeal K L) (hD : D ≠ ⊤) :
    ∃ F : LieIdeal K L, IsAtom F ∧ ¬ F ≤ D ∧
      Function.Injective (fun x : F =>
        (LieAlgebra.ad K L (x : L)).comp F.toSubmodule.subtype) ∧
      (Set.range (fun x : F =>
        (LieAlgebra.ad K L (x : L)).comp F.toSubmodule.subtype)).Infinite := by
  have missing : ∃ F : LieIdeal K L, IsAtom F ∧ ¬ F ≤ D := by
    by_contra! hall
    apply hD
    apply top_unique
    rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)]
    exact sSup_le fun F hF => hall F hF
  obtain ⟨F, hF, hmiss⟩ := missing
  haveI : LieAlgebra.IsSimple K F :=
    LieAlgebra.IsSemisimple.isSimple_of_isAtom F hF
  haveI : Nontrivial F := LieAlgebra.IsSimple.nontrivial K F
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  haveI : Infinite F := Infinite.of_injective (fun c : K => c • v)
    (smul_left_injective K hv)
  have inj : Function.Injective (fun x : F =>
      (LieAlgebra.ad K L (x : L)).comp F.toSubmodule.subtype) := by
    intro x y h
    apply (LieModule.toEnd_eq_iff K F F).mp
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact LinearMap.congr_fun h z
  exact ⟨F, hF, hmiss, inj, Set.infinite_range_of_injective inj⟩

end Q473.MissingAtom2638
#print axioms Q473.MissingAtom2638.missing_atom_ad
