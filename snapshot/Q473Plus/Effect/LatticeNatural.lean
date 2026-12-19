import Q473Plus.Effect.LatticeDivision
namespace Q473Plus.Effect.RankTables
open Q473.Main
variable {V U G : Type} [AddCommGroup V] [AddCommGroup U] [AddCommGroup G]
  (L : AddSubgroup V) (M : AddSubgroup U) (i : V →+ U)
  (hi : ∀ x, i x ∈ M ↔ x ∈ L)
  (N : ℕ) (div : Function.Surjective (fun x : V => N • x))
  (torsion : ∀ x : U, N • x = 0 → x = 0) (full : ∀ y ∈ M, ∃ x, i x = y)

theorem lattice_natural (e : ↥(division (U ⧸ M) N) ≃+ G)
    (f : V →+ V) (hf : ∀ v ∈ L, f v ∈ L) (a : U →+ U) (ha : ∀ u ∈ M, a u ∈ M)
    (comm : ∀ v, i (f v) = a (i v))
    (g : G →+ G)
    (nat : ∀ x, (e.symm (g x)).val = QuotientAddGroup.map M M a ha (e.symm x).val)
    (x : G) :
    let t := (latticeDivision L M i hi N div torsion full).trans e
    (t.symm (g x)).val = QuotientAddGroup.map L L f hf (t.symm x).val := by
  let d := latticeDivision L M i hi N div torsion full
  have eq (z : G) : latticeMap L M i hi ((d.trans e).symm z).val = (e.symm z).val :=
    congrArg Subtype.val (d.apply_symm_apply (e.symm z))
  have square (v : V ⧸ L) :
      latticeMap L M i hi (QuotientAddGroup.map L L f hf v) =
        QuotientAddGroup.map M M a ha (latticeMap L M i hi v) := by
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective L v
    change QuotientAddGroup.mk' M (i (f w)) = QuotientAddGroup.mk' M (a (i w))
    rw [comm]
  change ((d.trans e).symm (g x)).val = QuotientAddGroup.map L L f hf ((d.trans e).symm x).val
  apply latticeMap_injective L M i hi
  rw [eq,square,eq,nat]
end Q473Plus.Effect.RankTables
