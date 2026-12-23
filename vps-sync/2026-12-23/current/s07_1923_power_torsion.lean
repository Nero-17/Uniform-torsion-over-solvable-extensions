import Mathlib

namespace Q473.S07PowerTorsion

def tors (A : Type*) [AddCommGroup A] (l : ℕ) : AddSubgroup A where
  carrier := {a | l • a = 0}
  zero_mem' := smul_zero l
  add_mem' := by
    intro a b ha hb
    change l • a = 0 at ha
    change l • b = 0 at hb
    change l • (a+b) = 0
    rw [smul_add, ha, hb, zero_add]
  neg_mem' := by
    intro a ha
    change l • a = 0 at ha
    change l • (-a) = 0
    rw [smul_neg, ha, neg_zero]

variable {A : Type*} [AddCommGroup A] (l r : ℕ)

def split : tors (Fin r → A) l ≃+ (Fin r → tors A l) where
  toFun f i := ⟨f.val i, congrFun (show l • f.val = 0 from f.property) i⟩
  invFun g := ⟨fun i => (g i).val, by
    change l • (fun i => (g i).val) = (0 : Fin r → A)
    funext i
    exact (g i).property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_add' _ _ := funext fun _ => Subtype.ext rfl

def restrictAut (σ : A ≃+ A) : tors A l ≃+ tors A l where
  toFun a := ⟨σ a.val, by
    change l • σ a.val = 0
    rw [← map_nsmul, show l • a.val = 0 from a.property, map_zero]⟩
  invFun a := ⟨σ.symm a.val, by
    change l • σ.symm a.val = 0
    rw [← map_nsmul, show l • a.val = 0 from a.property, map_zero]⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.val)
  right_inv a := Subtype.ext (σ.apply_symm_apply a.val)
  map_add' a b := Subtype.ext (map_add σ a.val b.val)

def pointwise (σ : A ≃+ A) : (Fin r → A) ≃+ (Fin r → A) where
  toFun f i := σ (f i)
  invFun f i := σ.symm (f i)
  left_inv f := funext fun i => σ.symm_apply_apply (f i)
  right_inv f := funext fun i => σ.apply_symm_apply (f i)
  map_add' f g := funext fun i => map_add σ (f i) (g i)

theorem intertwine (σ : A ≃+ A) (f : tors (Fin r → A) l) :
    split l r (restrictAut l (pointwise r σ) f) =
      pointwise r (restrictAut l σ) (split l r f) := by
  funext i
  exact Subtype.ext rfl

theorem intertwine_apply (σ : A ≃+ A) (f : tors (Fin r → A) l) (i : Fin r) :
    (split l r (restrictAut l (pointwise r σ) f) i).val = σ (f.val i) := rfl

theorem inverse_apply (g : Fin r → tors A l) (i : Fin r) :
    ((split l r).symm g).val i = (g i).val := rfl

end Q473.S07PowerTorsion
