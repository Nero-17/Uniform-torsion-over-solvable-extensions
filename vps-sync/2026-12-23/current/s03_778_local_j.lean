import Q473Plus.Surface.AdelicFour
import s03_778_action
import s03_778_reduce

noncomputable section
namespace Q473Plus.Surface.Local778
open Matrix Q473.CE74 Q473Plus.Surface778

variable (ℓ : ℕ) [Fact ℓ.Prime]

private def asGL : symplecticGroup (Fin 2) ℤ_[ℓ] →*
    Matrix.GeneralLinearGroup (Fin 2 ⊕ Fin 2) ℤ_[ℓ] where
  toFun g := ⟨g.val, (g⁻¹).val,
    congrArg (fun x : symplecticGroup (Fin 2) ℤ_[ℓ] => x.val) (mul_inv_cancel g),
    congrArg (fun x : symplecticGroup (Fin 2) ℤ_[ℓ] => x.val) (inv_mul_cancel g)⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

private def flat : symplecticGroup (Fin 2) ℤ_[ℓ] →*
    Matrix.GeneralLinearGroup (Fin 4) ℤ_[ℓ] :=
  (blockGL ℤ_[ℓ] 2).symm.toMonoidHom.comp (asGL ℓ)

private theorem recover (g : symplecticGroup (Fin 2) ℤ_[ℓ]) :
    blockGL ℤ_[ℓ] 2 (flat ℓ g) = asGL ℓ g :=
  (blockGL ℤ_[ℓ] 2).apply_symm_apply (asGL ℓ g)

private theorem flat_mem (g : symplecticGroup (Fin 2) ℤ_[ℓ]) :
    flat ℓ g ∈ standardFour ℤ_[ℓ] := by
  refine (standardFour_mem _).mpr ⟨1, (four_multiplier _ _).mpr ?_⟩
  rw [recover, one_smul]
  exact SymplecticGroup.mem_iff'.mp g.property

def j : symplecticGroup (Fin 2) ℤ_[ℓ] →* fourFactor ℓ :=
  (evalFour ℓ).symm.toMonoidHom.comp
    ((flat ℓ).codRestrict (standardFour ℤ_[ℓ]) (flat_mem ℓ))

def M (g : symplecticGroup (Fin 2) ℤ_[ℓ]) : Matrix (Fin 4) (Fin 4) ℤ_[ℓ] :=
  (evalFour ℓ (j ℓ g)).val.val

theorem block_M (g : symplecticGroup (Fin 2) ℤ_[ℓ]) :
    blockMatrix ℤ_[ℓ] 2 (M ℓ g) = g.val := by
  change (blockGL ℤ_[ℓ] 2 (flat ℓ g)).val = g.val
  rw [recover]
  rfl

theorem j_injective : Function.Injective (j ℓ) := by
  intro g h he
  apply Subtype.ext
  rw [← block_M ℓ g, ← block_M ℓ h]
  unfold M
  rw [he]

theorem integral_action (g : symplecticGroup (Fin 2) ℤ_[ℓ]) (x : Fin 4 → ℤ_[ℓ]) :
    blockVector ℤ_[ℓ] 2 (M ℓ g *ᵥ x) = g.val *ᵥ blockVector ℤ_[ℓ] 2 x := by
  exact (blockMatrix_mulVec (n := 2) (M ℓ g) x).trans
    (congrArg (fun A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ_[ℓ] => A *ᵥ blockVector ℤ_[ℓ] 2 x) (block_M ℓ g))

theorem residual_action (g : symplecticGroup (Fin 2) ℤ_[ℓ]) (y : Fin 4 → ZMod ℓ) :
    blockVector (ZMod ℓ) 2 (((Reduction.r ℓ).mapMatrix (M ℓ g)) *ᵥ y) =
      (Action778.reduction (Reduction.r ℓ) g).val *ᵥ blockVector (ZMod ℓ) 2 y := by
  have h : blockMatrix (ZMod ℓ) 2 ((Reduction.r ℓ).mapMatrix (M ℓ g)) =
      (Action778.reduction (Reduction.r ℓ) g).val := by
    change (blockMatrix ℤ_[ℓ] 2 (M ℓ g)).map (Reduction.r ℓ) = g.val.map (Reduction.r ℓ)
    rw [block_M]
  exact (blockMatrix_mulVec (n := 2) ((Reduction.r ℓ).mapMatrix (M ℓ g)) y).trans
    (congrArg (fun A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod ℓ) => A *ᵥ blockVector (ZMod ℓ) 2 y) h)

end Q473Plus.Surface.Local778
