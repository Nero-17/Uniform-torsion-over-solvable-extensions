import Q473Plus.Effect.SegreFrame
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {k : Type} [Field k] {r n : ℕ}

noncomputable def segreCoordinates (idx : Fin n ≃ TripleIndex r) :
    (Fin n → k) ≃ₗ[k] (TripleIndex r → k) where
  toFun x := x ∘ idx.symm
  invFun x := x ∘ idx
  left_inv := by intro x; ext; simp
  right_inv := by intro x; ext; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

noncomputable def segreChange (idx : Fin n ≃ TripleIndex r)
    (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) :=
  ((segreCoordinates idx).trans (segreFrame f)).trans (segreCoordinates idx).symm

theorem segreChange_point (idx : Fin n ≃ TripleIndex r)
    (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) (x y z : Fin r → k) :
    segreChange idx f (segrePoint x y z ∘ idx) = segrePoint (f x) (f y) (f z) ∘ idx := by
  have h : segreCoordinates idx (segrePoint x y z ∘ idx) = segrePoint x y z := by
    ext; simp [segreCoordinates]
  rw [segreChange,LinearEquiv.trans_apply,LinearEquiv.trans_apply,h,segreFrame_point]
  rfl

theorem segre_hilbert [IsAlgClosed k] (idx : Fin n ≃ TripleIndex r)
    (f : (Fin r → k) ≃ₗ[k] (Fin r → k))
    (I : Ideal (MvPolynomial (Fin 1 × Fin n) k)) (d : ℕ) :
    Module.finrank k ↥(I.restrictScalars k ⊓ homogeneousSubmodule (Fin 1 × Fin n) k d) =
    Module.finrank k ↥((Ideal.map (framePull 1 (segreChange idx f)).toRingHom I).restrictScalars k ⊓
      homogeneousSubmodule (Fin 1 × Fin n) k d) :=
  framePull_hilbert (segreChange idx f) I d
end Q473Plus.Effect.Atlas.Query
