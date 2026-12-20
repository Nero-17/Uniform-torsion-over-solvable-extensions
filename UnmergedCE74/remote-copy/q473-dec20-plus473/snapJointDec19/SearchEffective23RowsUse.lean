import SearchEffective23RowsCodec
import Q473Plus.Effect.EquationAtlasCheck
namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] [DecidableEq K] [Encodable K] (α : K)
  (solve : Query K Empty → Bool)

def atlasRowsCheck23 (n index code : ℕ) : Bool :=
  match atlasRowsDecode23 n index with
  | none => false
  | some rows => equationAtlasCheck solve (fun i => atlasReadRow23 α (rows i)) code

theorem atlasRowsCheck_iff23 (n index code : ℕ) :
    atlasRowsCheck23 α solve n index code = true ↔
      ∃ E : Fin n → List (Formula K (Fin n)), atlasDecode α index = some E ∧
        equationAtlasCheck solve E code = true := by
  constructor
  · unfold atlasRowsCheck23
    cases h : atlasRowsDecode23 n index with
    | none => simp
    | some rows =>
      intro good
      exact ⟨fun i => atlasReadRow23 α (rows i),
        (atlasRowsSource23 α index _).mpr ⟨rows,h,fun i => rfl⟩,good⟩
  · rintro ⟨E,h,good⟩
    obtain ⟨rows,hd,hr⟩ := (atlasRowsSource23 α index E).mp h
    have e : (fun i => atlasReadRow23 α (rows i)) = E := funext hr
    unfold atlasRowsCheck23
    rw [hd]
    exact (congrArg (fun P => equationAtlasCheck solve P code) e).trans good

#print axioms atlasRowsCheck_iff23
end Q473Plus.Effect.Payload
