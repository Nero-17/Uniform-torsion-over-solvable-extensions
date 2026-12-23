import s05_r1440_scalar_lattice

noncomputable section
namespace Q473.S05.FactorIntersection1440
open Q473.S05.Scalar1440

variable {W : Type*} [AddCommGroup W]

def Carries (f : W ≃+ W) (P Q : AddSubgroup W) : Prop :=
  (∀ x ∈ P, f x ∈ Q) ∧ (∀ y ∈ Q, f.symm y ∈ P)

variable {f : W ≃+ W} {P Q R T : AddSubgroup W}

def restrict (h : Carries f P Q) : P ≃+ Q where
  toFun x := ⟨f x, h.1 x x.property⟩
  invFun y := ⟨f.symm y, h.2 y y.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv y := Subtype.ext (f.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add f (x : W) (y : W))

abbrev cut (D C : AddSubgroup W) : AddSubgroup D := C.comap D.subtype

def quot (h : Carries f P Q) (k : Carries f R T) :
    (P ⧸ cut P R) ≃+ (Q ⧸ cut Q T) := by
  let e := restrict h
  let u := QuotientAddGroup.map (cut P R) (cut Q T) e.toAddMonoidHom
    (fun x hx => k.1 x hx)
  let v := QuotientAddGroup.map (cut Q T) (cut P R) e.symm.toAddMonoidHom
    (fun y hy => k.2 y hy)
  refine { toFun := u, invFun := v, map_add' := map_add u,
           left_inv := ?_, right_inv := ?_ }
  · intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (cut P R) z
    exact congrArg (QuotientAddGroup.mk' (cut P R)) (e.symm_apply_apply x)
  · intro z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (cut Q T) z
    exact congrArg (QuotientAddGroup.mk' (cut Q T)) (e.apply_symm_apply y)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
abbrev Four (D : Type*) := (D × D) × (D × D)
variable (E : Submodule ℤ V) (S : Submodule ℚ V) (a c : ℤ) (U : Four V ≃+ Four V)

abbrev A := ((fourth E).toAddSubgroup.map U.toAddMonoidHom) ⊓
  (fourth (S.restrictScalars ℤ)).toAddSubgroup
abbrev B := (((fourth E).toAddSubgroup.map U.toAddMonoidHom).map
  (factor (V := V) a c).toAddMonoidHom) ⊓ (fourth (S.restrictScalars ℤ)).toAddSubgroup
abbrev O := (fourth E ⊓ fourth (S.restrictScalars ℤ)).toAddSubgroup

theorem moveA : Carries (factor a c) (A E S U) (B E S a c U) := by
  have hs := (lattice E S a c).2.1
  constructor
  · intro x hx
    exact ⟨⟨x, hx.1, rfl⟩, hs.1 x hx.2⟩
  · intro y hy
    refine ⟨?_, hs.2 y hy.2⟩
    obtain ⟨x, hx, he⟩ := hy.1
    change factor a c x = y at he
    rw [← he, AddEquiv.symm_apply_apply]
    exact hx

theorem moveO : Carries (factor a c) (O E S) (O E S) :=
  (lattice E S a c).2.2

def onA : A E S U ≃+ B E S a c U := restrict (moveA E S a c U)
def onO : O E S ≃+ O E S := restrict (moveO E S a c)

def leftQuot := quot (moveA E S a c U) (moveO E S a c)
def rightQuot := quot (moveO E S a c) (moveA E S a c U)

theorem indices :
    (cut (A E S U) (O E S)).index = (cut (B E S a c U) (O E S)).index ∧
    (cut (O E S) (A E S U)).index = (cut (O E S) (B E S a c U)).index :=
  ⟨Nat.card_congr (leftQuot E S a c U).toEquiv,
   Nat.card_congr (rightQuot E S a c U).toEquiv⟩

end Q473.S05.FactorIntersection1440
