import Q473Plus.Effect.Symmetry
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Matrix
variable {R k Ω I J : Type} [Field k] [Field Ω] [Algebra k Ω] {m r p : ℕ}

def extendParams (J : Type) (f : Formula (R ⊕ I) (Fin r)) :
    Formula (R ⊕ (J ⊕ I)) (Fin r) :=
  f.recode (fun b => .coeff (Sum.map id Sum.inr b)) Formula.var

theorem extendParams_poly (c : R → k) (x : I → Ω) (y : J → Ω)
    (f : Formula (R ⊕ I) (Fin r)) :
    (extendParams J f).poly (familyCoeff c (Sum.elim y x)) = f.poly (familyCoeff c x) := by
  induction f with
  | coeff b => cases b <;> rfl
  | var i => rfl
  | _ => simp_all [extendParams,Formula.recode,Formula.poly]

def fixedSymmetry (one : R) (base : Fin p → I) (origin : Fin r → I)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) : Query R I :=
  symmetry one base origin variety graph (fun i => extendParams _ (g i))

theorem fixedSymmetry_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R)
    (hc : c one = 1) (base : Fin p → I) (origin : Fin r → I)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (x : I → Ω) :
    holds c (fixedSymmetry one base origin variety graph g) x ↔
    ∃ M : (Matrix (Fin r) (Fin r) Ω)ˣ,
      (∀ u : Fin r → Ω, u ≠ 0 ∧ holds c variety (Sum.elim (x ∘ base) (fun j => u j.2)) →
        holds c graph (Sum.elim (x ∘ base) (triple u (M.val *ᵥ u) (x ∘ origin)))) ∧
      Ideal.span (Set.range fun i => aeval (fun j => ∑ l, C (M.val j l) * X l)
        ((g i).poly (familyCoeff c x))) = equations (familyCoeff c x) g := by
  rw [fixedSymmetry,symmetry_spec ref c one hc]
  simp only [equations,extendParams_poly]
end Q473Plus.Effect.Atlas.Query
