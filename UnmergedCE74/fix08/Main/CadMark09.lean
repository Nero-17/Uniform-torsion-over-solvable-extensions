import Q473Plus.Cad.Multisection

namespace Q473Plus.Cad

variable {P G Γ ι J : Type*} [Group P] [Group G] [Group Γ]
  [MulAction P J] [Finite J] [MulAction G ι]

theorem mark_index09 (j : J) :
    0 < (MulAction.stabilizer P j).index ∧
    (MulAction.stabilizer P j).index ≤ Nat.card J := by
  have h : (MulAction.stabilizer P j).index = Nat.card (MulAction.orbit P j) :=
    (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P j)).symm
  rw [h]
  letI : Nonempty (MulAction.orbit P j) := ⟨⟨j, 1, one_smul P j⟩⟩
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective (fun x : MulAction.orbit P j => (x : J)) Subtype.val_injective⟩

theorem StalkAction.marked_index09 (A : StalkAction G Γ ι) (i : ι)
    (ρ : P →* Γ) (surj : Function.Surjective ρ) (j : J)
    (lift : MulAction.stabilizer P j →* MulAction.stabilizer G i)
    (commutes : ∀ h : MulAction.stabilizer P j, A.onBlock i (lift h) = ρ h) :
    (A.onBlock i).range.FiniteIndex ∧ (A.onBlock i).range.index ≤ Nat.card J := by
  obtain ⟨pos, bound⟩ := mark_index09 (P := P) j
  haveI : (MulAction.stabilizer P j).FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr pos.ne'
  exact ⟨multisection_finite ρ surj (A.onBlock i) _ lift commutes,
    le_trans (Nat.le_of_dvd pos (multisection_index ρ surj (A.onBlock i) _ lift commutes)) bound⟩

theorem StalkAction.marked_nonopen09 [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : StalkAction G Γ ι) (i : ι)
    (ρ : P →* Γ) (surj : Function.Surjective ρ) (j : J)
    (lift : MulAction.stabilizer P j →* MulAction.stabilizer G i)
    (commutes : ∀ h : MulAction.stabilizer P j, A.onBlock i (lift h) = ρ h)
    (H : Subgroup G) (T : Subgroup Γ)
    (identified : blockImage (MulAction.stabilizer G i) (A.onBlock i) H = T)
    (closed : IsClosed (T : Set Γ)) (bad : ¬ IsOpen (T : Set Γ)) :
    H.index = 0 := by
  by_contra hn
  haveI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hn
  haveI : (A.onBlock i).range.FiniteIndex := (A.marked_index09 i ρ surj j lift commutes).1
  have ht := blockImage_finiteIndex (MulAction.stabilizer G i) (A.onBlock i) H
  rw [identified] at ht
  haveI : T.FiniteIndex := ht
  exact bad (T.isOpen_of_isClosed_of_finiteIndex closed)

end Q473Plus.Cad

