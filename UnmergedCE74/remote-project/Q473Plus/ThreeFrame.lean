import Q473Plus.AllImages
import Q473.PrimeBridge.FromLevels
noncomputable section
open Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
open Matrix Filter Topology
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem three_frame (analytic : GeometricUniformisation) (A : AbelianVariety K) (dim : A.dim = m) :
    ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GeneralLinearGroup (Fin (2*m)) (ZMod 3),
      IsOpen (ρ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) ∧
      ∃ e : killedBy A.Points 3 1 ≃+ (Fin (2*m) → ZMod 3),
        ∀ (s : Gal K) (x y : killedBy A.Points 3 1), s • x.val = y.val → (ρ s).val *ᵥ e x = e y := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let E := allVarietyCoordinates analytic 3 A dim
  let τ := E.representation (Gal K)
  let ρ := (GeneralLinearGroup.map (n := Fin (2*m)) (PadicInt.toZModPow (p := 3) 1)).comp τ
  refine ⟨ρ,?_,E.coord 1 (by decide),E.representation_apply (Gal K) 1 (by decide)⟩
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let _ : MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) A.Points := inferInstanceAs (MulAction (Gal K) A.Points)
  have h := eventually_level_matrix_eq (Γ := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) τ 1 (E.coord 1 (by decide)).toAddMonoidHom
    (E.coord 1 (by decide)).surjective (fun x => A.point_stabilizer_isOpen x)
    (E.representation_apply (Gal K) 1 (by decide)) z
  filter_upwards [h] with y hy
  exact (show ρ y = ρ z from Units.ext hy).trans (show ρ z = 1 from hz)
end Q473Plus
