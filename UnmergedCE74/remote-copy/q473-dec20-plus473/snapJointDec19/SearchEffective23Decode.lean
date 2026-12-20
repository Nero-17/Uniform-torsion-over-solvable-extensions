import Q473Plus.Effect.FractionGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
set_option maxHeartbeats 2300000

abbrev FractionData23 (L J : Type) (l d p : ℕ) :=
  Σ e b c : ℕ, (ℕ × (J → ℕ)) × (J → ℕ × (J → ℕ)) × (J → ℕ) ×
    (Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L) ×
    (Fin d → Formula L (Fin p)) × Formula L (Fin d)

variable {L J : Type} [Fintype J] [Encodable L] [Encodable J] {l n d p : ℕ}

def fractionEncode23 (a : FractionData23 L J l d p) : ℕ :=
  let ⟨e,b,c,s,W,inv,U,mapCode,q⟩ := a
  let k := Encodable.encode ((e,b,c,s,W,inv,Encodable.encode U) : SectionDigits J)
  Encodable.encode ((k,mapCode,q) : PlanDigits L d p)

def fractionDecode23 (code : ℕ) : Option (FractionData23 L J l d p) := do
  let (k,mapCode,q) ← Encodable.decode (α := PlanDigits L d p) code
  let (e,b,c,s,W,inv,u) ← Encodable.decode (α := SectionDigits J) k
  let U ← Encodable.decode (α := Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L) u
  return ⟨e,b,c,s,W,inv,U,mapCode,q⟩

theorem fractionDecode_encode23 (a : FractionData23 L J l d p) :
    fractionDecode23 (fractionEncode23 a) = some a := by
  rcases a with ⟨e,b,c,s,W,inv,U,mapCode,q⟩
  simp only [fractionEncode23, fractionDecode23, Encodable.encodek,
    Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def]

variable [Field L] [DecidableEq L]
  (test : Formula L (Fin n) → Bool) (B T : J → FractionPair L n)
  (X : Fin l → FractionPair L n) (G : J → Fin d → FractionPair L n)
  (solve : Query L Empty → Bool) (eqs : List (Formula L (Fin d)))
  (F : List (Formula L (Fin p))) (ok : HasPresentation F)
  (emit : DigitEmit L J l d p) (e b c : ℕ) (s : ℕ × (J → ℕ))
  (W : J → ℕ × (J → ℕ)) (inv : J → ℕ)
  (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L)
  (mapCode : Fin d → Formula L (Fin p)) (q : Formula L (Fin d))

theorem fractionGate_encode23 :
    fractionGate test B T X G solve eqs F ok emit
      (fractionEncode23 (⟨e,b,c,s,W,inv,U,mapCode,q⟩ : FractionData23 L J l d p)) =
      some (emit e b c s W inv U mapCode) ↔
    fractionWitness test B T X G e b c s W inv U = true ∧
      syntaxMapGate solve eqs F ok mapCode q = true := by
  simp only [fractionGate, fractionEncode23, Encodable.encodek, Option.bind_eq_bind,
    Option.bind_some]
  cases h : fractionWitness test B T X G e b c s W inv U <;>
    cases g : syntaxMapGate solve eqs F ok mapCode q <;> simp

#print axioms fractionDecode_encode23
#print axioms fractionGate_encode23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
