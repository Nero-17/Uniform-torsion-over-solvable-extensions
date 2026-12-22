import Q473Plus.Effect.ConeQuery

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}

def localRecode (g : Formula (R ⊕ Fin p) (Fin 1 × Fin r)) :
    Formula (R ⊕ (Fin r ⊕ Fin p)) (Fin r) :=
  g.recode (Sum.elim (fun a => .coeff (.inl a)) (fun i => .coeff (.inr (.inr i))))
    (fun j => .var j.2)

theorem localRecode_poly (c : R → k) (x : Fin p → Ω) (u : Fin r → Ω)
    (g : Formula (R ⊕ Fin p) (Fin 1 × Fin r)) :
    (localRecode g).poly (familyCoeff c (Sum.elim u x)) =
      MvPolynomial.rename Prod.snd (g.poly (familyCoeff c x)) := by
  induction g with
  | coeff a => cases a <;> simp [localRecode,Formula.recode,Formula.poly,familyCoeff]
  | _ => simp_all [localRecode,Formula.recode,Formula.poly]

end Q473Plus.Effect.Atlas.Query

