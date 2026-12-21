import TateGeo20
import TateGeo32

namespace Q473Plus.Effect.RankTables
open Q473.ITateProd Q473.Variety Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)
  (A : AbelianVariety K) (B : AbelianVariety E)
  (u : A.Points ≃+ B.Points) (p : ℕ) [Fact p.Prime]

noncomputable def geo44Tower :
    geometricTate A p ≃ₗ[ℤ_[p]] geometricTate B p :=
  geo32Tower p (geo30Primary p u)

theorem geo44Tower_apply (x : geometricTate A p) (n : ℕ) :
    ((geo44Tower A B u p x).val n).val = u (x.val n).val := rfl

theorem geo44Galois
    (hu : ∀ (σ : Field.absoluteGaloisGroup K) (x : A.Points),
      u (σ • x) = gal20 e σ • u x)
    (σ : Field.absoluteGaloisGroup K) (x : geometricTate A p) :
    geo44Tower A B u p (primaryGaloisRep A p σ x) =
      primaryGaloisRep B p (gal20 e σ) (geo44Tower A B u p x) := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact hu σ (x.val n).val

theorem geo44Range
    (hu : ∀ (σ : Field.absoluteGaloisGroup K) (x : A.Points),
      u (σ • x) = gal20 e σ • u x) :
    Set.range (fun σ : Field.absoluteGaloisGroup K =>
      ((geo44Tower A B u p).symm.trans (primaryGaloisRep A p σ)).trans
        (geo44Tower A B u p)) = Set.range (primaryGaloisRep B p) := by
  have eq (σ : Field.absoluteGaloisGroup K) :
      ((geo44Tower A B u p).symm.trans (primaryGaloisRep A p σ)).trans
        (geo44Tower A B u p) = primaryGaloisRep B p (gal20 e σ) := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (geo44Tower A B u p).surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact geo44Galois e A B u p hu σ x
  ext f
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨gal20 e σ, (eq σ).symm⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨σ, rfl⟩ := (gal20 e).surjective τ
    exact ⟨σ, eq σ⟩

end Q473Plus.Effect.RankTables
