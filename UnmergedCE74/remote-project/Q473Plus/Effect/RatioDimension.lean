import Q473Plus.Effect.FullImageDimension
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules)

def ratioDimension : Cardinal :=
  letI := baseField π
  ⨆ n : ℕ, Algebra.trdeg K
    (IntermediateField.adjoin K (allSectionRatios (linePower D (n+1))))

theorem full_of_sup {d : ℕ} (hd : 0 < d) (h : ratioDimension π D = d) :
    fullImageDimension π D d := by
  letI := baseField π
  let F := fun n : ℕ => Algebra.trdeg K
    (IntermediateField.adjoin K (allSectionRatios (linePower D (n+1))))
  change (⨆ n, F n) = _ at h
  have low : ((d-1 : ℕ) : Cardinal) < ⨆ n, F n := by
    rw [h]
    exact_mod_cast Nat.sub_lt hd Nat.one_pos
  obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup low
  refine ⟨n+1,Nat.succ_pos _,le_antisymm ((le_ciSup (f := F) Cardinal.bddAbove_of_small n).trans_eq h) ?_⟩
  have lt : F n < Cardinal.aleph0 := lt_of_le_of_lt ((le_ciSup (f := F) Cardinal.bddAbove_of_small n).trans_eq h) (Cardinal.lt_aleph0.mpr ⟨d,rfl⟩)
  have eq := Cardinal.cast_toNat_of_lt_aleph0 lt
  change (d : Cardinal) ≤ F n
  rw [← eq] at hn ⊢
  have aux : d - 1 < (F n).toNat := by exact_mod_cast hn
  exact_mod_cast (show d ≤ (F n).toNat by omega)
end
end Q473Plus.Effect.Payload
