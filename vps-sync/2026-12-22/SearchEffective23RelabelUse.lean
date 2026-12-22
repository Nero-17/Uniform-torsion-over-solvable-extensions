import SearchEffective23RowsUse
import SearchEffective23Relabel
namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] [DecidableEq K] [Encodable K] {n : ℕ} (α : K)
  (solve : Query K Empty → Bool) (ρ : Fin n → Fin n)

theorem atlasRelabel_check23 (rows : ProjectiveAtlasCode n) (code : ℕ) :
    atlasRowsCheck23 α solve n (atlasRowsEncode23 (atlasRelabelRows23 ρ rows)) code =
      equationAtlasCheck solve
        (fun i : Fin n => (atlasReadRow23 α (rows i)).map (fun a => a.relabel ρ)) code := by
  apply Bool.eq_iff_iff.mpr
  rw [atlasRowsCheck_iff23]
  have dec := atlasRelabel_decode23 α ρ rows
  constructor
  · rintro ⟨E,hE,good⟩
    have e := Option.some.inj (hE.symm.trans dec)
    exact (congrArg (fun P => equationAtlasCheck solve P code) e).symm.trans good
  · intro good
    exact ⟨_,dec,good⟩

#print axioms atlasRelabel_check23
end Q473Plus.Effect.Payload
