import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {X Y : Scheme.{0}} {ι : Type}

theorem openGlue135 (U : X.Opens) (V : ι → X.Opens) (sub : ∀ i, V i ≤ U)
    (cov : U ≤ iSup V) (s : ∀ i, Γ(X,V i))
    (compat : ∀ i j,
      (X.presheaf.map (homOfLE (show V i ⊓ V j ≤ V i from inf_le_left)).op).hom (s i) =
      (X.presheaf.map (homOfLE (show V i ⊓ V j ≤ V j from inf_le_right)).op).hom (s j)) :
    ∃! a : Γ(X,U), ∀ i, (X.presheaf.map (homOfLE (sub i)).op).hom a = s i := by
  have h : TopCat.Presheaf.IsCompatible X.presheaf V s := by
    intro i j
    exact compat i j
  exact X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (sub i)) cov s h

theorem openDetect135 (U : X.Opens) (V : ι → X.Opens) (sub : ∀ i, V i ≤ U)
    (cov : U ≤ iSup V) (a b : Γ(X,U))
    (h : ∀ i, (X.presheaf.map (homOfLE (sub i)).op).hom a =
      (X.presheaf.map (homOfLE (sub i)).op).hom b) : a = b := by
  let s := fun i => (X.presheaf.map (homOfLE (sub i)).op).hom b
  have e (i j : ι) :
      X.presheaf.map (homOfLE (sub i)).op ≫
        X.presheaf.map (homOfLE (show V i ⊓ V j ≤ V i from inf_le_left)).op =
      X.presheaf.map (homOfLE (sub j)).op ≫
        X.presheaf.map (homOfLE (show V i ⊓ V j ≤ V j from inf_le_right)).op := by
    rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
    rfl
  exact (openGlue135 U V sub cov s (fun i j =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (e i j)) b)).unique h (fun _ => rfl)

theorem openRegular135 (U : X.Opens) (V : ι → X.Opens) (sub : ∀ i, V i ≤ U)
    (cov : U ≤ iSup V) (a : Γ(X,U))
    (reg : ∀ i, Function.Injective (fun z : Γ(X,V i) =>
      (X.presheaf.map (homOfLE (sub i)).op).hom a * z)) :
    Function.Injective (fun z : Γ(X,U) => a * z) := by
  intro x y h
  apply openDetect135 U V sub cov
  intro i
  apply reg i
  simpa only [map_mul] using congrArg (X.presheaf.map (homOfLE (sub i)).op).hom h
end Cartier473
