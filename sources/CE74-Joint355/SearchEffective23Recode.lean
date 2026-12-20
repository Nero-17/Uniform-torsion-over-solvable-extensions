import SearchEffective23Decode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
set_option maxHeartbeats 2300000
variable {L J : Type} [Field L] [Fintype J] [Encodable L] [Encodable J] [DecidableEq L]
  {l n d p : ℕ} (test : Formula L (Fin n) → Bool) (B T : J → FractionPair L n)
  (X : Fin l → FractionPair L n) (G : J → Fin d → FractionPair L n)
  (solve : Query L Empty → Bool) (eqs : List (Formula L (Fin d)))
  (F : List (Formula L (Fin p))) (ok : HasPresentation F) (emit : DigitEmit L J l d p)

def fractionRead23 (a : FractionData23 L J l d p) : Option RawRequest :=
  let ⟨e,b,c,s,W,inv,U,mapCode,q⟩ := a
  if fractionWitness test B T X G e b c s W inv U && syntaxMapGate solve eqs F ok mapCode q
  then some (emit e b c s W inv U mapCode) else none

theorem fractionGate_read23 (code : ℕ) :
    fractionGate test B T X G solve eqs F ok emit code =
      (fractionDecode23 code).bind (fractionRead23 test B T X G solve eqs F ok emit) := by
  unfold fractionGate fractionDecode23
  cases hp : Encodable.decode (α := PlanDigits L d p) code with
  | none => rfl
  | some a =>
    rcases a with ⟨k,mapCode,q⟩
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases hd : Encodable.decode (α := SectionDigits J) k with
    | none => rfl
    | some z =>
      rcases z with ⟨e,b,c,s,W,inv,u⟩
      simp only [Option.bind_some]
      cases hu : Encodable.decode (α := Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L) u <;> rfl

theorem fractionGate_recode23 (code : ℕ) (a : FractionData23 L J l d p)
    (h : fractionDecode23 code = some a) :
    fractionGate test B T X G solve eqs F ok emit (fractionEncode23 a) =
      fractionGate test B T X G solve eqs F ok emit code := by
  rw [fractionGate_read23, fractionGate_read23, fractionDecode_encode23, h]

theorem fractionGate_recover23 (code : ℕ) (out : RawRequest)
    (h : fractionGate test B T X G solve eqs F ok emit code = some out) :
    ∃ a : FractionData23 L J l d p, fractionDecode23 code = some a ∧
      fractionGate test B T X G solve eqs F ok emit (fractionEncode23 a) = some out ∧
      (let ⟨e,b,c,s,W,inv,U,mapCode,q⟩ := a
       fractionWitness test B T X G e b c s W inv U = true ∧
       syntaxMapGate solve eqs F ok mapCode q = true ∧ emit e b c s W inv U mapCode = out) := by
  have h' := h
  rw [fractionGate_read23] at h'
  cases hd : fractionDecode23 (L := L) (J := J) (l := l) (d := d) (p := p) code with
  | none => rw [hd] at h'; contradiction
  | some a =>
    refine ⟨a, rfl, (fractionGate_recode23 test B T X G solve eqs F ok emit code a hd).trans h, ?_⟩
    rw [hd] at h'
    rcases a with ⟨e,b,c,s,W,inv,U,mapCode,q⟩
    simp only [Option.bind_some, fractionRead23] at h'
    cases hw : fractionWitness test B T X G e b c s W inv U <;>
      cases hm : syntaxMapGate solve eqs F ok mapCode q <;> simp [hw, hm] at h' ⊢
    exact h'

#print axioms fractionGate_recode23
#print axioms fractionGate_recover23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
