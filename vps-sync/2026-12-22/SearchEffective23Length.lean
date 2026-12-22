import Mathlib.Computability.Primrec.List

namespace SearchEffective23Min

def encodedLengths (x : ℕ) : List ℕ :=
  ((Encodable.decode x : Option (List (List ℕ))).getD []).map List.length

theorem encodedLengths_prim : Primrec encodedLengths := by
  unfold encodedLengths
  exact Primrec.list_map (Primrec.option_getD.comp Primrec.decode (Primrec.const []))
    (Primrec.list_length.comp Primrec.snd).to₂

theorem encodedLookup_prim :
    Primrec₂ (fun x i => (encodedLengths x).getD i 0) :=
  (Primrec.list_getD 0).comp (encodedLengths_prim.comp Primrec.fst) Primrec.snd

@[simp] theorem encodedLengths_encode (rows : List (List ℕ)) :
    encodedLengths (Encodable.encode rows) = rows.map List.length := by
  simp [encodedLengths]

end SearchEffective23Min
