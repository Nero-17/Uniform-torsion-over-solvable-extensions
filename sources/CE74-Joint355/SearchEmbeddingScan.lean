import SearchAbsoluteCandidates
namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload
set_option synthInstance.maxSize 4500
variable {L : Type} [Field L] [DecidableEq L] (a : L) (p : Coeff)

def embeddingScan (n : ℕ) : Option Coeff :=
  match Encodable.decode (α := Coeff) n with
  | none => none
  | some c => if Payload.value (Payload.value a c) p = 0 then some c else none

theorem embeddingScan_spec (n : ℕ) (c : Coeff) :
    embeddingScan a p n = some c ↔ Encodable.decode n = some c ∧
      Payload.value (Payload.value a c) p = 0 := by
  unfold embeddingScan
  cases Encodable.decode (α := Coeff) n with
  | none => simp
  | some d =>
    simp only [Option.some.injEq]
    by_cases e : d = c
    · subst d
      split <;> simp_all
    · split <;> simp [e]

variable [NumberField L] (i : ℕ) (hp : decodeCoeff p = absoluteRational i)
include hp

theorem embeddingScan_iff (n : ℕ) (c : Coeff) :
    embeddingScan a p n = some c ↔ Encodable.decode n = some c ∧
      ∃! f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] L,
        f (AdjoinRoot.root (absoluteRational i)) = Payload.value a c := by
  rw [embeddingScan_spec, ← decode_value, hp, absoluteEmbedding_iff]

theorem embeddingScan_hit {q : Coeff} (rep : Payload.Represents q a)
    (f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] L) :
    ∃ c : Coeff, embeddingScan a p (Encodable.encode c) = some c ∧
      f (AdjoinRoot.root (absoluteRational i)) = Payload.value a c := by
  let c := Payload.encode a rep.2 (f (AdjoinRoot.root (absoluteRational i)))
  refine ⟨c.val,?_,c.property.symm⟩
  rw [embeddingScan_spec,Encodable.encodek, ← decode_value, hp,c.property,
    aeval_algHom_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero]
  exact ⟨rfl,rfl⟩

#print axioms embeddingScan_iff
#print axioms embeddingScan_hit
end Q473Plus.Effect.FiniteProof
