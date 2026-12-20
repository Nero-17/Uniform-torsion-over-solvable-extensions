import TateGeo31
import IImageGalois

namespace Q473Plus.Effect.RankTables
open Q473.ITateProd Q473.Variety

variable (p : ℕ) [Fact p.Prime] {M N : Type*}
  [AddCommGroup M] [AddCommGroup N] [Module ℤ_[p] M] [Module ℤ_[p] N]

noncomputable def geo32Tower (e : M ≃+ N) :
    tower ℤ_[p] p M ≃ₗ[ℤ_[p]] tower ℤ_[p] p N := { geo31Tower ℤ_[p] p e with
  map_smul' a x := by
    apply Subtype.ext
    funext n
    let y := geo31Tower ℤ_[p] p e x
    change e (a • x.val n) = a • y.val n
    rw [scalarLevel a x, scalarLevel a y, map_nsmul]
    rfl }

theorem geo32Tower_apply (e : M ≃+ N) (x : tower ℤ_[p] p M) (n : ℕ) :
    (geo32Tower p e x).val n = e (x.val n) := rfl

theorem geo32Galois {K : Type} [Field K] (A B : AbelianVariety K)
    (e : ↥(primary p A.Points) ≃+ ↥(primary p B.Points))
    (σ : Field.absoluteGaloisGroup K)
    (hσ : ∀ x, e (primaryAction p (geometricPointAction A) σ x) =
      primaryAction p (geometricPointAction B) σ (e x))
    (x : geometricTate A p) :
    geo32Tower p e (primaryGaloisRep A p σ x) =
      primaryGaloisRep B p σ (geo32Tower p e x) := by
  apply Subtype.ext
  funext n
  exact hσ (x.val n)

end Q473Plus.Effect.RankTables


namespace Q473Plus.Effect.RankTables
open Q473.ITateProd Q473.Variety
variable {K : Type} [Field K] (A B F : AbelianVariety K)
  (e : F.Points ≃+ (Fin 4 → A.Points × B.Points))
  (p : ℕ) [Fact p.Prime]

noncomputable def geo32Four :
    geometricTate F p ≃ₗ[ℤ_[p]]
      tower ℤ_[p] p ↥(primary p (Fin 4 → A.Points × B.Points)) :=
  geo32Tower p (geo30Primary p e)

theorem geo32Four_apply
    (he : ∀ (σ : Field.absoluteGaloisGroup K) (x : F.Points) (j : Fin 4),
      e (σ • x) j = (σ • (e x j).1, σ • (e x j).2))
    (σ : Field.absoluteGaloisGroup K) (x : geometricTate F p) (n : ℕ) (j : Fin 4) :
    ((geo32Four A B F e p (primaryGaloisRep F p σ x)).val n).val j =
      (σ • (((geo32Four A B F e p x).val n).val j).1,
       σ • (((geo32Four A B F e p x).val n).val j).2) :=
  he σ (x.val n).val j

end Q473Plus.Effect.RankTables
