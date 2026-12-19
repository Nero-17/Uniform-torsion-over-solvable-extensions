import Q473Plus.Effect.FieldEquation
namespace Q473Plus.Effect.Payload
open Nat.Partrec.Code
set_option synthInstance.maxSize 1000
variable {D E : Type} [Primcodable D] [Primcodable E]

def Implements (c : Nat.Partrec.Code) (f : D →. E) : Prop :=
  ∀ x y, Encodable.encode y ∈ Nat.Partrec.Code.eval c (Encodable.encode x) ↔ y ∈ f x

theorem machine_exists (f : D →. E) (hf : Partrec f) :
    ∃ c : Nat.Partrec.Code, Implements c f := by
  unfold Partrec at hf
  obtain ⟨c,h⟩ := exists_code.mp hf
  refine ⟨c,fun x y => ?_⟩
  rw [h]
  simp [Part.mem_bind_iff,Part.mem_map_iff,Encodable.encode_injective.eq_iff]

def execute (c : Nat.Partrec.Code) (f : D →. E) (hc : Implements c f)
    (x : D) (halts : ∃ y, y ∈ f x) : {y : E // y ∈ f x} := by
  let attempt := fun k => (evaln k c (Encodable.encode x)).bind (Encodable.decode (α := E))
  let test := fun k => match evaln k c (Encodable.encode x), attempt k with
    | some n, some y => decide (n = Encodable.encode y)
    | _, _ => false
  have hit : ∃ k, test k = true := by
    obtain ⟨y,hy⟩ := halts
    obtain ⟨k,hk⟩ := evaln_complete.mp ((hc x y).mpr hy)
    refine ⟨k,?_⟩
    simp only [Option.mem_def] at hk
    simp [test,attempt,hk]
  let found := certificate id (fun i => ⟨i,rfl⟩) test hit
  have ok := found.property
  unfold test at ok
  cases h : attempt found.val with
  | none => simp [h] at ok
  | some y =>
    refine ⟨y,(hc x y).mp (evaln_sound (k := found.val) ?_)⟩
    rw [h] at ok
    cases e : evaln found.val c (Encodable.encode x) <;> simp [e] at ok ⊢
    exact ok
end Q473Plus.Effect.Payload
