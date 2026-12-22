import Q473Plus.Effect.ReductionGraph
namespace Q473Plus.Effect.RankTables
open Q473.Main
variable {V U : Type} [AddCommGroup V] [AddCommGroup U]
    (L : AddSubgroup V) (M : AddSubgroup U) (i : V →+ U)
    (hi : ∀ x, i x ∈ M ↔ x ∈ L)
noncomputable def latticeMap : (V ⧸ L) →+ (U ⧸ M) :=
  QuotientAddGroup.map L M i (fun x hx => (hi x).mpr hx)

theorem latticeMap_injective : Function.Injective (latticeMap L M i hi) := by
  apply (injective_iff_map_eq_zero _).2
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective L y
  change QuotientAddGroup.mk' M (i x) = 0 at hy
  exact (QuotientAddGroup.eq_zero_iff x).mpr ((hi x).mp ((QuotientAddGroup.eq_zero_iff _).mp hy))

noncomputable def latticeDivision (N : ℕ) (div : Function.Surjective (fun x : V => N • x))
    (torsion : ∀ x : U, N • x = 0 → x = 0) (full : ∀ y ∈ M, ∃ x, i x = y) :
    ↥(division (V ⧸ L) N) ≃+ ↥(division (U ⧸ M) N) := by
  let q := latticeMap L M i hi
  let r : ↥(division (V ⧸ L) N) →+ ↥(division (U ⧸ M) N) :=
    { toFun := fun x => ⟨q x.val,by
        change N • q x.val = 0
        rw [← map_nsmul,show N • x.val = 0 from x.property,map_zero]⟩
      map_zero' := Subtype.ext (map_zero q)
      map_add' := fun a b => Subtype.ext (map_add q a.val b.val) }
  refine AddEquiv.ofBijective r ⟨fun _ _ h => Subtype.ext
    (latticeMap_injective L M i hi (congrArg Subtype.val h)),?_⟩
  intro y
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk'_surjective M y.val
  have h : N • u ∈ M := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' M (N • u) = 0
    rw [map_nsmul,hu]
    exact y.property
  obtain ⟨x,hx⟩ := full _ h
  obtain ⟨v,hv⟩ := div x
  change N • v = x at hv
  have eq : i v = u := by
    apply sub_eq_zero.mp
    apply torsion
    rw [smul_sub,← map_nsmul,hv,hx,sub_self]
  refine ⟨⟨QuotientAddGroup.mk' L v,?_⟩,?_⟩
  · change N • QuotientAddGroup.mk' L v = 0
    rw [← map_nsmul,hv]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((hi x).mp (hx.symm ▸ h))
  · apply Subtype.ext
    change QuotientAddGroup.mk' M (i v) = y.val
    rw [eq,hu]
end Q473Plus.Effect.RankTables
