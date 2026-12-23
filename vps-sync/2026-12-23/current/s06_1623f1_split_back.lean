import Mathlib

open CategoryTheory
namespace Q473.SplitBack1623

variable {C : Type*} [Category C] [Preadditive C] {A X Y : C}

private theorem one_side (iX : X ⟶ A) (pX : A ⟶ X) (iY : Y ⟶ A) (pY : A ⟶ Y)
    (hx : iX ≫ pX = 𝟙 X) (hy : iY ≫ pY = 𝟙 Y)
    (u v : A ⟶ A) (a : ℕ)
    (hu : u = (pX ≫ iX) ≫ u ≫ (pY ≫ iY))
    (huv : u ≫ v = a • (pX ≫ iX)) :
    (iX ≫ u ≫ pY) ≫ (iY ≫ v ≫ pX) = a • 𝟙 X := by
  have idem : (pY ≫ iY) ≫ (pY ≫ iY) = pY ≫ iY := by
    rw [Category.assoc, ← Category.assoc iY pY iY, hy, Category.id_comp]
  have right : u ≫ (pY ≫ iY) = u := by
    calc
      _ = ((pX ≫ iX) ≫ u ≫ (pY ≫ iY)) ≫ (pY ≫ iY) :=
        congrArg (fun z : A ⟶ A => z ≫ (pY ≫ iY)) hu
      _ = u := by rw [Category.assoc, Category.assoc u, idem, ← hu]
  calc
    _ = iX ≫ ((u ≫ (pY ≫ iY)) ≫ v) ≫ pX := by simp only [Category.assoc]
    _ = a • (iX ≫ (pX ≫ iX) ≫ pX) := by
      rw [right, huv, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
    _ = a • 𝟙 X := by rw [Category.assoc pX, hx, Category.comp_id, hx]

theorem split_back (iX : X ⟶ A) (pX : A ⟶ X) (iY : Y ⟶ A) (pY : A ⟶ Y)
    (hx : iX ≫ pX = 𝟙 X) (hy : iY ≫ pY = 𝟙 Y)
    (u v : A ⟶ A) (a : ℕ)
    (hu : u = (pX ≫ iX) ≫ u ≫ (pY ≫ iY))
    (hv : v = (pY ≫ iY) ≫ v ≫ (pX ≫ iX))
    (huv : u ≫ v = a • (pX ≫ iX)) (hvu : v ≫ u = a • (pY ≫ iY)) :
    let x := iX ≫ u ≫ pY
    let y := iY ≫ v ≫ pX
    x ≫ y = a • 𝟙 X ∧ y ≫ x = a • 𝟙 Y :=
  ⟨one_side iX pX iY pY hx hy u v a hu huv,
   one_side iY pY iX pX hy hx v u a hv hvu⟩

end Q473.SplitBack1623
