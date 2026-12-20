import ExactJoinLie21Complete

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

theorem bounded_layers_iff_stable {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K)
    (fin : ∀ h, Finite (torsionOver A (solvableLayer K h))) :
    (∃ B : ℕ, ∀ h, Nat.card (torsionOver A (solvableLayer K h)) ≤ B) ↔
      ∃ n, ∀ k ≥ n, layers A k = layers A n := by
  classical
  letI : ∀ h, Finite (layers A h) := fun h =>
    Finite.of_injective (layerEquiv A h) (layerEquiv A h).injective
  have size (h : ℕ) : Nat.card (torsionOver A (solvableLayer K h)) =
      ((layers A h : Set (SolTorsion A))).ncard :=
    (Nat.card_congr (layerEquiv A h).toEquiv).symm.trans (Nat.card_coe_set_eq _)
  simp only [size]
  constructor
  · rintro ⟨B,hB⟩
    have finiteRange : (Set.range (fun h => (layers A h : Set (SolTorsion A)).ncard)).Finite :=
      (Set.finite_Iic B).subset (by rintro _ ⟨h,rfl⟩; exact hB h)
    have hne : finiteRange.toFinset.Nonempty := ⟨_, finiteRange.mem_toFinset.mpr ⟨0,rfl⟩⟩
    obtain ⟨n,hn⟩ := finiteRange.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hmax (k : ℕ) : (layers A k : Set (SolTorsion A)).ncard ≤ (layers A n : Set (SolTorsion A)).ncard := by
      change (layers A n : Set (SolTorsion A)).ncard = _ at hn
      rw [hn]
      exact Finset.le_max' _ _ (finiteRange.mem_toFinset.mpr ⟨k,rfl⟩)
    refine ⟨n,fun k hnk => le_antisymm ?_ (layers_mono A hnk)⟩
    by_contra h
    have strict : (layers A n : Set (SolTorsion A)) ⊂ (layers A k : Set (SolTorsion A)) :=
      ⟨layers_mono A hnk,h⟩
    exact (not_lt_of_ge (hmax k))
      (Set.ncard_lt_ncard strict (Set.toFinite _))
  · rintro ⟨n,hn⟩
    refine ⟨(layers A n : Set (SolTorsion A)).ncard,fun k => ?_⟩
    rcases le_total k n with h | h
    · exact Set.ncard_le_ncard (show (layers A k : Set (SolTorsion A)) ⊆
        (layers A n : Set (SolTorsion A)) from layers_mono A h) (Set.toFinite _)
    · rw [hn k h]

theorem bounded_iff_no_solvable_residual {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], GradedFreeLieReferences p)
    (huryn : HurynFixedVariety) :
    (∃ B : ℕ, ∀ h, Nat.card (torsionOver i.variety (solvableLayer i.K h)) ≤ B) ↔
      ∀ p : ℕ, ∀ [Fact p.Prime], ∀ W,
        ∀ hw : simpleUnder (rationalAction (actualImage analytic p i)) ⊤ W,
          ¬ Group.IsSolvable (residualImage (actualImage analytic p i) W hw.2.1) := by
  obtain ⟨fin,_,_,_,_,criterion⟩ := member_fixed_complete_graded analytic i faltings refs huryn
  exact (bounded_layers_iff_stable i.variety fin).trans criterion

#print axioms bounded_iff_no_solvable_residual
end Q473Plus

