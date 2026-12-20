import SearchProject21Cut

namespace Q473Plus.Effect.FiniteProof.Project19

def depFinCode.{u} : (n : ℕ) → (B : Fin n → Type u) →
    [inst : ∀ i, Encodable (B i)] → Encodable (∀ i, B i)
  | 0, B, _ => Encodable.ofLeftInverse (fun _ => ()) (fun _ => fun i => Fin.elim0 i)
      (fun g => funext fun i => Fin.elim0 i)
  | n+1, B, inst => by
    letI := depFinCode n (fun i => B i.succ) (inst := fun i => inst i.succ)
    exact Encodable.ofLeftInverse
      (fun g : ∀ i, B i => (g 0, fun i : Fin n => g i.succ))
      (fun v => Fin.cases (motive := B) v.1 v.2)
      (fun g => funext fun i => Fin.cases rfl (fun _ => rfl) i)

#print axioms depFinCode
end Q473Plus.Effect.FiniteProof.Project19
