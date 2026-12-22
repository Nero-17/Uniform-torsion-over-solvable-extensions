import Mathlib.AlgebraicGeometry.Morphisms.Smooth
namespace Q473Open
open CategoryTheory AlgebraicGeometry
theorem resSmooth {X B : Scheme.{0}} (π : X ⟶ B)
    (U : X.Opens) (V : B.Opens) (e : U ≤ π ⁻¹ᵁ V) (hs : Smooth (U.ι ≫ π)) :
    Smooth (π.resLE V U e) := by
  have : Smooth (π.resLE V U e ≫ V.ι) := by rw [Scheme.Hom.resLE_comp_ι]; exact hs
  let p := π.resLE V U e
  let a := Limits.pullback.fst (p ≫ V.ι) V.ι
  let b := Limits.pullback.snd (p ≫ V.ι) V.ι
  have ha : IsIso a := by unfold a; infer_instance
  have hb : Smooth b := by unfold b p; infer_instance
  have he : a ≫ p = b := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc]
    exact Limits.pullback.condition
  have eq : inv a ≫ b = p := by rw [← he, IsIso.inv_hom_id_assoc]
  change Smooth p
  rw [← eq]
  infer_instance
#print axioms resSmooth
end Q473Open
