import TateGeo92
import TateGeo105

namespace Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E) (p n : ℕ)

theorem geo125Transfer
    (x : Additive (rootsOfUnity (p^(n+1)) (AlgebraicClosure K))) :
    geo89Incl (AlgebraicClosure E) (p^n) (rootChange92 e p n (rootDown91 p n x)) =
      p • geo89Incl (AlgebraicClosure E) (p^(n+1)) (rootChange92 e p (n+1) x) := by
  rw [rootChange92_down, geo105Transfer]

theorem geo125Inverse
    (y : Additive (rootsOfUnity (p^(n+1)) (AlgebraicClosure E))) :
    (rootChange92 e p n).symm (rootDown91 p n y) =
      rootDown91 p n ((rootChange92 e p (n+1)).symm y) := by
  apply (rootChange92 e p n).injective
  rw [AddEquiv.apply_symm_apply, rootChange92_down, AddEquiv.apply_symm_apply]

theorem geo125Pairing_iff
    (x : Additive (rootsOfUnity (p^(n+1)) (AlgebraicClosure K)))
    (y : Additive (rootsOfUnity (p^n) (AlgebraicClosure K))) :
    rootDown91 p n x = y ↔
      p • geo89Incl (AlgebraicClosure E) (p^(n+1)) (rootChange92 e p (n+1) x) =
        geo89Incl (AlgebraicClosure E) (p^n) (rootChange92 e p n y) := by
  rw [← geo125Transfer, (geo89Incl_injective (L := AlgebraicClosure E) (p^n)).eq_iff,
    (rootChange92 e p n).injective.eq_iff]

end Q473Plus.Cad.LevelThree
