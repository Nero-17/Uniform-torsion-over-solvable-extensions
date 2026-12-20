import Q473Plus.Effect.CheckOrbit
namespace Q473Plus.Effect.Atlas.Query
variable {R k : Type} [Field k] {p : ℕ}

theorem transferChecks (c : R → k) (one : R) (valid : Query R (Fin p))
    (orbit : Query R (Fin p ⊕ Fin p)) (solver : Query R Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
      ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (D : PresentationCode R p) :
    checkOrbit solver one valid orbit D = true ↔
      acceptable (Ω := Ω) c (fun x => holds c valid x)
        (fun x y => holds c orbit (Sum.elim x y)) D :=
  checkOrbit_spec c solver (correct Ω) one valid orbit _ _ (fun _ => Iff.rfl)
    (fun _ _ => Iff.rfl) D

end Q473Plus.Effect.Atlas.Query
