import Q473Plus.Effect.PartialRun
namespace Q473Plus.Effect.Payload
open Nat.Partrec.Code
variable {D E : Type} [Primcodable D] [Primcodable E] {B : Type} {T : Type*} [Encodable B]

def runCandidate (machine : Nat.Partrec.Code) (input : B → Option D)
    (output : B → E → Option T) (v : ℕ) : Option T :=
  let (tag,r) := Nat.unpair v
  let (ans,fuel) := Nat.unpair r
  match Encodable.decode (α := B) tag, Encodable.decode (α := E) ans with
  | some b, some y =>
    match input b with
    | none => none
    | some x =>
      if evaln fuel machine (Encodable.encode x) = some (Encodable.encode y) then
        output b y
      else none
  | _, _ => none

theorem runCandidate_exact (machine : Nat.Partrec.Code) (f : D →. E)
    (hc : Implements machine f) (input : B → Option D) (output : B → E → Option T) (q : T) :
    (∃ v, runCandidate machine input output v = some q) ↔
      ∃ b x y, input b = some x ∧ y ∈ f x ∧ output b y = some q := by
  constructor
  · rintro ⟨v,h⟩
    unfold runCandidate at h
    cases hv : Nat.unpair v with
    | mk tag r =>
      cases hr : Nat.unpair r with
      | mk ans fuel =>
        cases hb : Encodable.decode (α := B) tag with
        | none => simp [hv,hr,hb] at h
        | some b =>
          cases hx : input b with
          | none => cases hy : Encodable.decode (α := E) ans <;> simp [hv,hr,hb,hx,hy] at h
          | some x =>
            cases hy : Encodable.decode (α := E) ans with
            | none => simp [hv,hr,hb,hy] at h
            | some y =>
              by_cases e : evaln fuel machine (Encodable.encode x) = some (Encodable.encode y)
              · exact ⟨b,x,y,hx,(hc x y).mp (evaln_sound (k := fuel) e),
                  by simpa [hv,hr,hb,hx,hy,e] using h⟩
              · simp [hv,hr,hb,hx,hy,e] at h
  · rintro ⟨b,x,y,hx,hy,hq⟩
    obtain ⟨fuel,h⟩ := evaln_complete.mp ((hc x y).mpr hy)
    simp only [Option.mem_def] at h
    exact ⟨Nat.pair (Encodable.encode b) (Nat.pair (Encodable.encode y) fuel),
      by simp [runCandidate,Nat.unpair_pair,hx,h,hq]⟩
end Q473Plus.Effect.Payload
