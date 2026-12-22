import Q473Plus.Effect.ProjectiveAtlasCode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] {n : ℕ} (α : K)

theorem atlasDecode_rows23 (code : ℕ) (E : Fin n → List (Formula K (Fin n))) :
    atlasDecode α code = some E ↔
      ∃ rows : ProjectiveAtlasCode n, Encodable.decode code = some rows ∧
        ∀ i, (rows i).map (atlasCoefficients (value α)) = E i := by
  unfold atlasDecode
  cases h : Encodable.decode (α := ProjectiveAtlasCode n) code with
  | none => simp
  | some rows =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro he
      exact ⟨rows,rfl,fun i => congrFun he i⟩
    · rintro ⟨r,rfl,hr⟩
      exact funext hr

variable [NumberField K] [DecidableEq K] (gen : IntermediateField.adjoin ℚ {α} = ⊤)

def atlasEncodeRows23 (E : Fin n → List (Formula K (Fin n))) : ProjectiveAtlasCode n :=
  fun i => (E i).map (atlasCoefficients (fun a => (encode α gen a).val))

theorem atlasRow_restore23 (E : Fin n → List (Formula K (Fin n))) (i : Fin n) :
    (atlasEncodeRows23 α gen E i).map (atlasCoefficients (value α)) = E i := by
  unfold atlasEncodeRows23
  rw [List.map_map]
  have h : (atlasCoefficients (I := Fin n) (value α)) ∘
      (atlasCoefficients (fun a => (encode α gen a).val)) = id :=
    funext (atlasCoefficients_inverse _ _ (fun a => (encode α gen a).property))
  rw [h,List.map_id]

theorem atlasDecode_encode23 (E : Fin n → List (Formula K (Fin n))) :
    atlasDecode α (Encodable.encode (atlasEncodeRows23 α gen E)) = some E :=
  (atlasDecode_rows23 α _ E).mpr
    ⟨atlasEncodeRows23 α gen E, Encodable.encodek _, atlasRow_restore23 α gen E⟩

theorem atlasRecode_bind23 {Y : Type} (code : ℕ) (E : Fin n → List (Formula K (Fin n)))
    (h : atlasDecode α code = some E) (run : (Fin n → List (Formula K (Fin n))) → Option Y) :
    (atlasDecode α (Encodable.encode (atlasEncodeRows23 α gen E))).bind run =
      (atlasDecode α code).bind run := by
  rw [atlasDecode_encode23, h]

#print axioms atlasDecode_rows23
#print axioms atlasDecode_encode23
#print axioms atlasRecode_bind23
end Q473Plus.Effect.Payload
