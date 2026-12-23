import s05_divide_corner_iso
import s05_divide_integral_det
import s05_corner

open CategoryTheory
open Q473.DivideCorner Q473.CE74.GramTransport

namespace Q473.TraceRetract

noncomputable section

variable {C : Type*} [Category C] [Preadditive C] (H : C ⥤ ModuleCat ℤ)
    [H.Additive] {A X Y : C}
    {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]

def mat (u : Module.Basis I ℤ (H.obj A)) (v : Module.Basis J ℤ (H.obj X))
    (f : A ⟶ X) : Matrix J I ℤ :=
  LinearMap.toMatrix u v (H.map f).hom

theorem mat_comp (u : Module.Basis I ℤ (H.obj A)) (v : Module.Basis J ℤ (H.obj X))
    (w : Module.Basis K ℤ (H.obj Y)) (f : A ⟶ X) (g : X ⟶ Y) :
    mat H u w (f ≫ g) = mat H v w g * mat H u v f := by
  unfold mat
  rw [H.map_comp, ModuleCat.hom_comp, LinearMap.toMatrix_comp u v w]

def pairing (u : Module.Basis I ℤ (H.obj A)) : LinearMap.BilinForm ℤ (A ⟶ A) :=
  LinearMap.mk₂ ℤ (fun x y : A ⟶ A => (mat H u u (x ≫ y)).trace)
    (by intros; simp only [mat, Preadditive.add_comp, CategoryTheory.Functor.map_add,
      ModuleCat.hom_add, map_add, Matrix.trace_add])
    (by intros; simp only [mat, Preadditive.zsmul_comp, CategoryTheory.Functor.map_zsmul,
      ModuleCat.hom_zsmul, map_zsmul, Matrix.trace_smul])
    (by intros; simp only [mat, Preadditive.comp_add, CategoryTheory.Functor.map_add,
      ModuleCat.hom_add, map_add, Matrix.trace_add])
    (by intros; simp only [mat, Preadditive.comp_zsmul, CategoryTheory.Functor.map_zsmul,
      ModuleCat.hom_zsmul, map_zsmul, Matrix.trace_smul])

variable (u : Module.Basis I ℤ (H.obj A)) (v : Module.Basis J ℤ (H.obj X))
    (i : A ⟶ X) (p : X ⟶ A) (h : i ≫ p = 𝟙 A)

include h in
theorem split_mat : mat H v u p * mat H u v i = 1 := by
  rw [← mat_comp H u v u i p, h]
  unfold mat
  rw [H.map_id, ModuleCat.hom_id, LinearMap.toMatrix_id]

theorem isometry (a b : A ⟶ A) :
    pairing H v (corner i p h a).val (corner i p h b).val = pairing H u a b := by
  change (mat H v v ((corner i p h a).val ≫ (corner i p h b).val)).trace =
    (mat H u u (a ≫ b)).trace
  rw [← corner_mul i p h b a]
  change (mat H v v (p ≫ (a ≫ b) ≫ i)).trace = _
  rw [mat_comp H v u v, mat_comp H u u v,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, split_mat H u v i p h, Matrix.one_mul]

def proj (j : A ⟶ X) (q : X ⟶ A) := (compress j q).toIntLinearMap

include h in
theorem idem (x : X ⟶ X) : proj i p (proj i p x) = proj i p x := by
  have hr := recover i p h (⟨compress i p x, x, rfl⟩ : (compress i p).range)
  change p ≫ (i ≫ compress i p x ≫ p) ≫ i = compress i p x at hr
  change (p ≫ i) ≫ compress i p x ≫ (p ≫ i) = compress i p x
  simpa only [Category.assoc] using hr

theorem mat_proj (x : X ⟶ X) :
    mat H v v (proj i p x) =
      Q473.Corner.compress (mat H u v i * mat H v u p) (mat H v v x) := by
  change mat H v v ((p ≫ i) ≫ x ≫ (p ≫ i)) = _
  rw [mat_comp H v v v, mat_comp H v v v, mat_comp H v u v p i] <;> rfl

include u h in
theorem adjoint (x y : X ⟶ X) :
    pairing H v (proj i p x) y = pairing H v x (proj i p y) := by
  change (mat H v v (proj i p x ≫ y)).trace = (mat H v v (x ≫ proj i p y)).trace
  rw [mat_comp H v v v, mat_comp H v v v, mat_proj H u v i p, mat_proj H u v i p]
  exact (Q473.Corner.corner _ _ (split_mat H u v i p h)
    (mat H v v y) (mat H v v x)).2.2.1.symm

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

def imageBasis (a : Module.Basis S ℤ (A ⟶ A)) :
    Module.Basis S ℤ (LinearMap.range (proj i p)) :=
  a.map (corner i p h)

theorem gram_image (a : Module.Basis S ℤ (A ⟶ A)) :
    gram (pairing H v) (fun j => (imageBasis i p h a j).val) =
      gram (pairing H u) a := by
  ext j k
  change pairing H v (corner i p h (a j)).val (corner i p h (a k)).val =
    pairing H u (a j) (a k)
  exact isometry H u v i p h _ _

def delta (g : ℕ) (P : ℕ → ℕ → ℝ) (d : ℕ) : ℝ :=
  let m := 8 * g
  (2 * (m : ℝ) * P m d ^ (4 * (4 * m ^ 2 - 1))) ^ (4 * m ^ 2)

include i p h in
theorem divide_trace (a : Module.Basis S ℤ (A ⟶ A)) (x : Module.Basis T ℤ (X ⟶ X))
    (star : (X ⟶ X) → (X ⟶ X))
    (pos : ∀ z, z ≠ 0 → 0 < pairing H v z (star z))
    (g d : ℕ) (P : ℕ → ℕ → ℝ)
    (bound : ((|(gram (pairing H v) x).det| : ℤ) : ℝ) ≤ delta g P d) :
    |(gram (pairing H u) a).det| ≠ 0 ∧
    |(gram (pairing H u) a).det| ∣ |(gram (pairing H v) x).det| ∧
    ((|(gram (pairing H u) a).det| : ℤ) : ℝ) ≤ delta g P d := by
  have reg : (pairing H v).SeparatingLeft := by
    intro z hz
    by_contra hn
    exact (pos z hn).ne' (hz (star z))
  obtain ⟨_, _, _, hn, hd, hl⟩ := Q473.S05Divide.integral_det
    (pairing H v) reg (proj i p) (idem i p h) (adjoint H u v i p h)
    x (imageBasis i p h a)
  rw [gram_image H u v i p h a] at hn hd hl
  refine ⟨hn, hd, le_trans ?_ bound⟩
  exact_mod_cast hl

end
end Q473.TraceRetract
