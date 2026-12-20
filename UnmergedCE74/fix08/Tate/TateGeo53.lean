import TateGeo43
import TateGeo44

namespace Q473Plus.Effect.RankTables
open Q473.ITateProd Q473.Variety Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)
  (A : AbelianVariety K) (p : ℕ) [Fact p.Prime]

theorem points53_add (x y : A.Points) :
    points43 e A (x + y) = points43 e A x + points43 e A y :=
  (points43 e A).map_add x y

theorem points53_inverse_add (x y : (model43 e A).variety.Points) :
    (points43 e A).symm (x + y) =
      (points43 e A).symm x + (points43 e A).symm y :=
  (points43 e A).symm.map_add x y

theorem points53_inverse_action (τ : Field.absoluteGaloisGroup E)
    (y : (model43 e A).variety.Points) :
    (points43 e A).symm (τ • y) = (gal20 e).symm τ • (points43 e A).symm y := by
  apply (points43 e A).injective
  rw [points43_equivariant, MulEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

noncomputable def geo53Tower :
    geometricTate A p ≃ₗ[ℤ_[p]] geometricTate (model43 e A).variety p :=
  geo44Tower A (model43 e A).variety (points43 e A) p

theorem geo53_action (σ : Field.absoluteGaloisGroup K) (x : geometricTate A p) :
    geo53Tower e A p (primaryGaloisRep A p σ x) =
      primaryGaloisRep (model43 e A).variety p (gal20 e σ) (geo53Tower e A p x) :=
  geo44Galois e A (model43 e A).variety (points43 e A) p
    (points43_equivariant e A) σ x

theorem geo53_range :
    Set.range (fun σ : Field.absoluteGaloisGroup K =>
      ((geo53Tower e A p).symm.trans (primaryGaloisRep A p σ)).trans
        (geo53Tower e A p)) =
      Set.range (primaryGaloisRep (model43 e A).variety p) :=
  geo44Range e A (model43 e A).variety (points43 e A) p (points43_equivariant e A)

end Q473Plus.Effect.RankTables
