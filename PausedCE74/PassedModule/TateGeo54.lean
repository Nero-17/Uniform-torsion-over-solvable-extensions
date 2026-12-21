import TateGeo43
import TateGeo44

namespace Q473Plus.Effect.RankTables
open Q473.ITateProd Q473.Variety Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)
  (A : AbelianVariety K) (p : ℕ) [Fact p.Prime]

noncomputable def geo54Tower :
    geometricTate A p ≃ₗ[ℤ_[p]] geometricTate (model43 e A).variety p :=
  geo44Tower A (model43 e A).variety (points43 e A) p

theorem geo54Galois (σ : Field.absoluteGaloisGroup K) (x : geometricTate A p) :
    geo54Tower e A p (primaryGaloisRep A p σ x) =
      primaryGaloisRep (model43 e A).variety p (gal20 e σ) (geo54Tower e A p x) :=
  geo44Galois e A (model43 e A).variety (points43 e A) p
    (points43_equivariant e A) σ x

theorem geo54Range :
    Set.range (fun σ : Field.absoluteGaloisGroup K =>
      ((geo54Tower e A p).symm.trans (primaryGaloisRep A p σ)).trans
        (geo54Tower e A p)) = Set.range (primaryGaloisRep (model43 e A).variety p) :=
  geo44Range e A (model43 e A).variety (points43 e A) p (points43_equivariant e A)

theorem geo54Restricted (H : Subgroup (Field.absoluteGaloisGroup K)) :
    Set.range (fun σ : H =>
      ((geo54Tower e A p).symm.trans (primaryGaloisRep A p σ.val)).trans
        (geo54Tower e A p)) =
    Set.range (fun τ : H.map (gal20 e).toMonoidHom =>
      primaryGaloisRep (model43 e A).variety p τ.val) := by
  have eq (σ : Field.absoluteGaloisGroup K) :
      ((geo54Tower e A p).symm.trans (primaryGaloisRep A p σ)).trans
        (geo54Tower e A p) = primaryGaloisRep (model43 e A).variety p (gal20 e σ) := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (geo54Tower e A p).surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact geo54Galois e A p σ x
  apply Set.ext
  intro f
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨gal20 e σ.val, σ.val, σ.property, rfl⟩, (eq σ.val).symm⟩
  · rintro ⟨⟨τ, hτ⟩, rfl⟩
    obtain ⟨σ, hσ, h⟩ := hτ
    change gal20 e σ = τ at h
    subst τ
    exact ⟨⟨σ, hσ⟩, eq σ⟩

end Q473Plus.Effect.RankTables
