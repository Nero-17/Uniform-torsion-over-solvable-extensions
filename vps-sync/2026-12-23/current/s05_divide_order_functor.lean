import s05_d5_order_corner
import s05_divide_trace_retract

open CategoryTheory Q473.TraceRetract Q473.CE74.OrderCorner Q473.CE74.GramTransport

namespace Q473.DivideOrderFunctor
noncomputable section

variable {C : Type*} [Category C] [Preadditive C] {A X : C}
    (H : C ⥤ ModuleCat ℤ) [H.Additive] {g : ℕ}
    {I S T : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (u : Module.Basis I ℤ (H.obj A))
    (v : Module.Basis (Fin (2*(8*g))) ℤ (H.obj X))
    (i : A ⟶ X) (p : X ⟶ A) (h : i ≫ p = 𝟙 A)

def rho : End X →+* Matrix (Fin (2*(8*g))) (Fin (2*(8*g))) ℤ where
  toFun x := mat H v v x.asHom
  map_zero' := by
    change mat H v v (0 : X ⟶ X) = 0
    simp [mat]
  map_one' := by
    change mat H v v (𝟙 X) = 1
    unfold mat
    rw [H.map_id, ModuleCat.hom_id, LinearMap.toMatrix_id]
  map_add' x y := by
    change mat H v v (x.asHom + y.asHom) = _
    simp only [mat, CategoryTheory.Functor.map_add, ModuleCat.hom_add, map_add]
  map_mul' x y := mat_comp H v v v y.asHom x.asHom

def idempotent : End X := End.of (p ≫ i)

theorem cut_proj (x : End X) :
    (cut (idempotent i p) x).asHom = proj i p x.asHom := rfl

def rangeAdd : LinearMap.range (proj i p) ≃+ LinearMap.range (cut (idempotent i p)) where
  toFun x := ⟨End.of x.val, by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨End.of y, congrArg End.of hy⟩⟩
  invFun x := ⟨x.val.asHom, by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y.asHom, congrArg End.asHom hy⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def cutBasis (a : Module.Basis S ℤ (A ⟶ A)) :
    Module.Basis S ℤ (LinearMap.range (cut (idempotent i p))) :=
  (imageBasis i p h a).map (rangeAdd i p).toIntLinearEquiv

def orderBasis (b : Module.Basis T ℤ (X ⟶ X)) : Module.Basis T ℤ (End X) :=
  b.map (End.addEquiv (X := X)).symm.toIntLinearEquiv

theorem form_pair (x y : End X) :
    form (rho H v) x y = pairing H v x.asHom y.asHom := by
  change (mat H v v x.asHom * mat H v v y.asHom).trace =
    (mat H v v (x.asHom ≫ y.asHom)).trace
  rw [mat_comp H v v v, Matrix.trace_mul_comm]

theorem order_data (a : Module.Basis S ℤ (A ⟶ A)) (b : Module.Basis T ℤ (X ⟶ X)) :
    mat H v u p * mat H u v i = 1 ∧
    rho H v (idempotent i p) = mat H u v i * mat H v u p ∧
    gram (form (rho H v)) (orderBasis b) = gram (pairing H v) b ∧
    gram (form (rho H v)) (fun s => (cutBasis i p h a s).val) =
      gram (pairing H u) a := by
  refine ⟨split_mat H u v i p h, mat_comp H v u v p i, ?_, ?_⟩
  · ext j k
    exact form_pair H v (orderBasis b j) (orderBasis b k)
  · rw [← gram_image H u v i p h a]
    ext j k
    exact form_pair H v (cutBasis i p h a j).val (cutBasis i p h a k).val

end
end Q473.DivideOrderFunctor
