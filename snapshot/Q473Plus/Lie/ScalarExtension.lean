import Q473Plus.Lie.PowerFixed
namespace Q473Plus.Lie.Grid.Model
open Matrix
variable {p m : ℕ} [Fact p.Prime]
local notation "T" => ((Fin m → ℚ_[p]) →L[ℚ_[p]] (Fin m → ℚ_[p]))
local notation "K" => AlgebraicClosure ℚ_[p]
theorem grid_scalar_extension (ι : Mat m p →+* T)
    (act : ∀ b w, ι b w = b.map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ w) :
    ∃ E : T →+* Module.End K (Fin m → K),
      (∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
        algebraMap K (Module.End K (Fin m → K)) (algebraMap ℚ_[p] K z)) ∧
      (∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] K).comp
        (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w) := by
  let M : T →+* Matrix (Fin m) (Fin m) ℚ_[p] :=
    LinearMap.toMatrixAlgEquiv'.toRingEquiv.toRingHom.comp ContinuousLinearMap.toLinearMapRingHom
  let B : Matrix (Fin m) (Fin m) ℚ_[p] →+* Matrix (Fin m) (Fin m) K :=
    (algebraMap ℚ_[p] K).mapMatrix
  refine ⟨Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (B.comp M),?_,?_⟩
  · intro z
    have hm : M (algebraMap ℚ_[p] T z) = algebraMap ℚ_[p] (Matrix (Fin m) (Fin m) ℚ_[p]) z :=
      LinearMap.toMatrixAlgEquiv'.commutes z
    have hb : B (algebraMap ℚ_[p] (Matrix (Fin m) (Fin m) ℚ_[p]) z) =
        algebraMap K (Matrix (Fin m) (Fin m) K) (algebraMap ℚ_[p] K z) := by
      ext i j
      by_cases h : i = j <;> simp [B, RingHom.mapMatrix_apply, Matrix.algebraMap_matrix_apply,h]
    simp only [RingHom.comp_apply,hm,hb]
    exact Matrix.toLinAlgEquiv'.commutes _
  · intro X w
    have h : (ι X).toLinearMap = Matrix.toLin' (X.map (algebraMap ℤ_[p] ℚ_[p])) :=
      LinearMap.ext (act X)
    have hm : M (ι X) = X.map (algebraMap ℤ_[p] ℚ_[p]) := by
      change LinearMap.toMatrix' (ι X).toLinearMap = _
      rw [h,LinearMap.toMatrix'_toLin']
    simp only [RingHom.comp_apply,hm]
    rfl
end Q473Plus.Lie.Grid.Model

