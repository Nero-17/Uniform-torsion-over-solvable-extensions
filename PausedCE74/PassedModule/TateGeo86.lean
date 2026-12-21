import TateGeo19
namespace Q473Plus.Cad.LevelThree
variable {K E : Type} [Field K] [Field E] (e : K ≃+* E) (p n : ℕ)

noncomputable def unit86 : (AlgebraicClosure K)ˣ ≃* (AlgebraicClosure E)ˣ where
  toFun := Units.map (closure19 e).toMonoidHom
  invFun := Units.map (closure19 e).symm.toMonoidHom
  left_inv x := Units.ext ((closure19 e).symm_apply_apply x.val)
  right_inv x := Units.ext ((closure19 e).apply_symm_apply x.val)
  map_mul' := (Units.map (closure19 e).toMonoidHom).map_mul

noncomputable def mu86 : ↥(rootsOfUnity (p^n) (AlgebraicClosure K)) ≃*
    ↥(rootsOfUnity (p^n) (AlgebraicClosure E)) where
  toFun x := ⟨unit86 e x.val, by
    change (unit86 e x.val)^(p^n) = 1
    rw [← map_pow, show x.val^(p^n) = 1 from x.property, map_one]⟩
  invFun y := ⟨(unit86 e).symm y.val, by
    change ((unit86 e).symm y.val)^(p^n) = 1
    rw [← map_pow, show y.val^(p^n) = 1 from y.property, map_one]⟩
  left_inv x := Subtype.ext ((unit86 e).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((unit86 e).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext ((unit86 e).map_mul x.val y.val)

theorem mu86_apply (x : ↥(rootsOfUnity (p^n) (AlgebraicClosure K))) :
    (mu86 e p n x).val.val = closure19 e x.val.val := rfl

theorem mu86_symm_apply (y : ↥(rootsOfUnity (p^n) (AlgebraicClosure E))) :
    ((mu86 e p n).symm y).val.val = (closure19 e).symm y.val.val := rfl

def down86 (F : Type) [Field F] (p n : ℕ) (x : ↥(rootsOfUnity (p^(n+1)) F)) :
    ↥(rootsOfUnity (p^n) F) :=
  ⟨x.val^p, by
    change (x.val^p)^(p^n) = 1
    rw [← pow_mul, ← pow_succ']
    exact x.property⟩

theorem mu86_down (x : ↥(rootsOfUnity (p^(n+1)) (AlgebraicClosure K))) :
    mu86 e p n (down86 _ p n x) = down86 _ p n (mu86 e p (n+1) x) :=
  Subtype.ext (map_pow (unit86 e) x.val p)

theorem mu86_symm_down (y : ↥(rootsOfUnity (p^(n+1)) (AlgebraicClosure E))) :
    (mu86 e p n).symm (down86 _ p n y) = down86 _ p n ((mu86 e p (n+1)).symm y) :=
  Subtype.ext (map_pow (unit86 e).symm y.val p)

end Q473Plus.Cad.LevelThree
