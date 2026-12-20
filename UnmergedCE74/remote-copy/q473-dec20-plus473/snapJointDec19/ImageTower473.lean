import ImageLevel473

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad

variable {K : Type} [Field K] [NumberField K]

theorem tower74_same_image (analytic : GeometricUniformisation)
    (A : AbelianVariety K) (N : ℕ) [NeZero N]
    (H J : Subgroup (Field.absoluteGaloisGroup K))
    (h : H.map (tower74_rep A N) = J.map (tower74_rep A N)) :
    (fun n => division A.Points N ⊓ fixed53 (D H n)) =
      (fun n => division A.Points N ⊓ fixed53 (D J n)) := by
  funext n
  apply SetLike.ext
  intro x
  change (x ∈ division A.Points N ∧ x ∈ fixed53 (D H n)) ↔
    (x ∈ division A.Points N ∧ x ∈ fixed53 (D J n))
  apply and_congr_right
  intro hx
  exact (tower74_fixed_series analytic A N H n ⟨x,hx⟩).trans (by
    rw [h]
    exact (tower74_fixed_series analytic A N J n ⟨x,hx⟩).symm)

end Q473Plus.Effect.RankTables
