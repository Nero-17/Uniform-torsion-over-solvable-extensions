import Q473Plus.ZarhinSpecialization

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Matrix

variable {N R : Type} [CommRing R]

def fourLeft8 (j : Fin 4) (n : N) : FourPairs N :=
  ![Sum.inl n, Sum.inr (.inr (.inl (.inl n))),
    Sum.inr (.inr (.inr (.inl (.inl n)))),
    Sum.inr (.inr (.inr (.inr (.inl n))))] j

def fourRight8 (j : Fin 4) (n : N) : FourPairs N :=
  ![Sum.inr (.inl n), Sum.inr (.inr (.inl (.inr n))),
    Sum.inr (.inr (.inr (.inl (.inr n)))),
    Sum.inr (.inr (.inr (.inr (.inr n))))] j

def fourCoordinates8 : (FourPairs N → R) ≃ₗ[R] (Fin 4 → (N → R) × (N → R)) where
  toFun x j := (x ∘ fourLeft8 j, x ∘ fourRight8 j)
  invFun y := Sum.elim (y 0).1 (Sum.elim (y 0).2
    (Sum.elim (Sum.elim (y 1).1 (y 1).2)
      (Sum.elim (Sum.elim (y 2).1 (y 2).2) (Sum.elim (y 3).1 (y 3).2))))
  left_inv x := by
    funext i
    rcases i with a | (b | ((c | d) | ((e | f) | (g | h)))) <;> rfl
  right_inv y := by
    funext j
    fin_cases j <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p g d : ℕ} [Fact p.Prime]

theorem zarhin_four_equivariant8 (analytic : GeometricUniformisation)
    (i : Member g d)
    (dual : Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (s : Gal i.K) (x : FourPairs (Fin (2*g)) → ℤ_[p]) (j : Fin 4) :
    fourCoordinates8 ((zarhinRep analytic i dual s).val *ᵥ x) j =
      ((tateRep analytic p i s).val *ᵥ (fourCoordinates8 x j).1,
       (dual s).val *ᵥ (fourCoordinates8 x j).2) := by
  let a := tateRep analytic p i s
  let b := dual s
  let pair := addBlock a b
  change fourCoordinates8 ((addBlock a (addBlock b
    (addBlock pair (addBlock pair pair)))).val *ᵥ x) j = _
  apply Prod.ext <;> funext n <;> fin_cases j <;>
    simp [fourCoordinates8, fourLeft8, fourRight8, pair, a, b, addBlock,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, FourPairs]

end Q473Plus
