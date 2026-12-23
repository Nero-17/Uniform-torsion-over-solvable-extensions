import s03_778_align
import s03_778_move_coords
import s03_778_action
import s03_778_realize
import s03_782_blocks
import s03_782_conj

noncomputable section
namespace Q473Plus.Surface778.GroupIso
open Matrix Q473.Blocks782

def C (K : Type*) [Field K] : V K ≃ₗ[K] (Reduction.Blocks → K) := (MoveCoords.E K).trans (Reduction.align K)

variable {K : Type*} [Field K]
private abbrev Sp (K : Type*) [Field K] := symplecticGroup (Fin 2) K

private theorem coord (x y : V K) :
    B x y = C K x ⬝ᵥ (J (Fin 2) K *ᵥ C K y) :=
  (MoveCoords.pairing x y).trans (Reduction.form_eq_J _ _)

private theorem realizes (g : symp K) :
    ∃ A : Sp K, ∀ x, A.val *ᵥ C K x = C K (g.val x) := by
  have hg : ∀ x y, B (g.val x) (g.val y) = B x y := g.property
  obtain ⟨ha, hs, _⟩ := Q473.CE74.Conj782.linear_and_conjugate g.val hg
  let e : V K ≃ₗ[K] V K :=
    { g.val with
      map_add' := ha
      map_smul' := hs }
  let t := (C K).symm.trans (e.trans (C K))
  have ht (x : V K) : t (C K x) = C K (g.val x) := by
    change C K (g.val ((C K).symm (C K x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hp : ∀ x y, t x ⬝ᵥ (J (Fin 2) K *ᵥ t y) = x ⬝ᵥ (J (Fin 2) K *ᵥ y) := by
    intro x y
    obtain ⟨a, rfl⟩ := (C K).surjective x
    obtain ⟨b, rfl⟩ := (C K).surjective y
    rw [ht, ht, ← coord, ← coord, hg]
  obtain ⟨A, hA⟩ := symplectic_realize_778 t hp
  exact ⟨A, fun x => (hA _).trans (ht x)⟩

private theorem mulAct (A D : Sp K) (x : Reduction.Blocks → K) :
    (A * D).val *ᵥ x = A.val *ᵥ (D.val *ᵥ x) :=
  (Matrix.mulVec_mulVec _ _ _).symm

private def back (A : Sp K) : symp K := by
  let F := fun (D : Sp K) (x : V K) => (C K).symm (D.val *ᵥ C K x)
  have h (D : Sp K) (x : V K) : C K (F D x) = D.val *ᵥ C K x :=
    (C K).apply_symm_apply _
  have inv (D E : Sp K) (he : D * E = 1) (x : V K) : F D (F E x) = x := by
    apply (C K).injective
    rw [h, h, ← mulAct, he]
    exact Matrix.one_mulVec _
  let g : Equiv.Perm (V K) :=
    ⟨F A, F A⁻¹, inv _ _ (inv_mul_cancel A), inv _ _ (mul_inv_cancel A)⟩
  refine ⟨g, ?_⟩
  intro x y
  change B (F A x) (F A y) = B x y
  rw [coord, coord, h, h]
  have hj := SymplecticGroup.mem_iff'.mp A.property
  calc
    _ = C K x ⬝ᵥ ((A.valᵀ * J (Fin 2) K * A.val) *ᵥ C K y) := by
      symm
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ = _ := by rw [hj]

private theorem back_apply (A : Sp K) (x : V K) :
    C K ((back A).val x) = A.val *ᵥ C K x :=
  (C K).apply_symm_apply _

private theorem uniqueAct (A D : Sp K)
    (h : ∀ x, A.val *ᵥ C K x = D.val *ᵥ C K x) : A = D := by
  apply Q473.CE74.Action778.faithful
  intro v
  obtain ⟨x, rfl⟩ := (C K).surjective v
  exact h x

def Φ (K : Type*) [Field K] : symp K ≃* symplecticGroup (Fin 2) K where
  toFun g := (realizes g).choose
  invFun := back
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply (C K).injective
    exact (back_apply _ x).trans ((realizes g).choose_spec x)
  right_inv A := by
    apply uniqueAct
    intro x
    exact ((realizes (back A)).choose_spec x).trans (back_apply A x)
  map_mul' g h := by
    apply uniqueAct
    intro x
    change (realizes (g * h)).choose.val *ᵥ C K x =
      ((realizes g).choose * (realizes h).choose).val *ᵥ C K x
    rw [mulAct, (realizes h).choose_spec, (realizes g).choose_spec]
    exact (realizes (g * h)).choose_spec x

theorem apply_coords (g : symp K) (x : V K) :
    (Φ K g).val *ᵥ C K x = C K (g.val x) :=
  (realizes g).choose_spec x

end Q473Plus.Surface778.GroupIso
