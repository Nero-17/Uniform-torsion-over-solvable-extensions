import SearchEffective23Patch

namespace SearchEffective23Min

variable {l : ℕ → ℕ} (sizes : ∀ x, Fin (l x) → ℕ)

def rowLength (x i : ℕ) : ℕ :=
  if h : i < l x then sizes x ⟨i,h⟩ else 0

private theorem decodeIndex (n k : ℕ) :
    (Encodable.decode k : Option (Fin n)) =
      if h : k < n then some ⟨k,h⟩ else none := by
  by_cases hk : k < n
  · rw [dif_pos hk]
    exact Encodable.encodek (⟨k,hk⟩ : Fin n)
  · rw [dif_neg hk]
    set_option pp.all true in
      simp [Encodable.decode, Fin.encodable, Encodable.ofEquiv, Subtype.encodable,
        Encodable.decodeSubtype, hk]

theorem patchTest_code (x t : ℕ) :
    patchTest sizes x t = decide (t.unpair.2 < rowLength sizes x t.unpair.1) := by
  unfold patchTest rowLength
  rw [Encodable.decode_sigma_val, decodeIndex]
  split
  · simp only [Option.bind_some, decodeIndex]
    split <;> simp_all
  · simp

theorem patchTest_computable (hc : Computable₂ (rowLength sizes)) :
    Computable₂ (patchTest sizes) := by
  have lt : Computable₂ (fun a b : ℕ => decide (a < b)) :=
    Primrec₂.to_comp Primrec.nat_lt.decide
  have u : Computable (fun p : ℕ × ℕ => p.2.unpair) :=
    Primrec.unpair.to_comp.comp Computable.snd
  have eq : patchTest sizes = fun x (t : ℕ) =>
      decide (t.unpair.2 < rowLength sizes x t.unpair.1) :=
    funext fun x => funext (patchTest_code sizes x)
  rw [eq]
  exact lt.comp (Computable.snd.comp u)
    (hc.comp Computable.fst (Computable.fst.comp u))

end SearchEffective23Min
