import TateGeo91

namespace Q473Plus.Cad.LevelThree
variable {K E : Type} [Field K] [Field E] (e : K ≃+* E) (p n : ℕ)

noncomputable def rootChange92 :
    Additive (rootsOfUnity (p ^ n) (AlgebraicClosure K)) ≃+
    Additive (rootsOfUnity (p ^ n) (AlgebraicClosure E)) where
  toFun x := Additive.ofMul (mu86 e p n x.toMul)
  invFun y := Additive.ofMul ((mu86 e p n).symm y.toMul)
  left_inv x := congrArg Additive.ofMul ((mu86 e p n).symm_apply_apply x.toMul)
  right_inv y := congrArg Additive.ofMul ((mu86 e p n).apply_symm_apply y.toMul)
  map_add' x y := congrArg Additive.ofMul (map_mul (mu86 e p n) x.toMul y.toMul)

theorem rootChange92_down (x : Additive (rootsOfUnity (p^(n+1)) (AlgebraicClosure K))) :
    rootChange92 e p n (rootDown91 p n x) =
      rootDown91 p n (rootChange92 e p (n+1) x) :=
  congrArg Additive.ofMul (mu86_down e p n x.toMul)

theorem rootChange92_step
    (high : ZMod (p^(n+1)) ≃+ Additive (rootsOfUnity (p^(n+1)) (AlgebraicClosure K)))
    (low : ZMod (p^n) ≃+ Additive (rootsOfUnity (p^n) (AlgebraicClosure K)))
    (step : rootDown91 p n (high 1) = low 1) :
    rootDown91 p n ((high.trans (rootChange92 e p (n+1))) 1) =
      (low.trans (rootChange92 e p n)) 1 := by
  change rootDown91 p n (rootChange92 e p (n+1) (high 1)) = rootChange92 e p n (low 1)
  rw [← rootChange92_down, step]

end Q473Plus.Cad.LevelThree
