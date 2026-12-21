import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarRootDisjoint279 {B Y : Type} (X : B → Type)
    (y : ∀ b, X b → Y) (read : ∀ b, Y → Option (X b))
    (restore : ∀ b x, read b (y b x) = some x) :
    ∃ e : (Σ b, X b) ↪ B × Y,
      (∀ b x, e ⟨b, x⟩ = (b, y b x)) ∧
      ∀ n : ℕ, Function.Injective
        (fun v : Fin n → (Σ b, X b) => fun i => e (v i)) := by
  let encode : (Σ b, X b) → B × Y := fun z => (z.1, y z.1 z.2)
  have hinj : Function.Injective encode := by
    rintro ⟨b, x⟩ ⟨c, t⟩ h
    have hbc : b = c := congrArg Prod.fst h
    cases hbc
    have hy : y b x = y b t := congrArg Prod.snd h
    have hxt : x = t := Option.some.inj
      ((restore b x).symm.trans ((congrArg (read b) hy).trans (restore b t)))
    cases hxt
    rfl
  refine ⟨⟨encode, hinj⟩, fun _ _ => rfl, ?_⟩
  intro n v w h
  funext i
  exact hinj (congrFun h i)

#print axioms polarRootDisjoint279
end Q473Plus.Effect.Payload
