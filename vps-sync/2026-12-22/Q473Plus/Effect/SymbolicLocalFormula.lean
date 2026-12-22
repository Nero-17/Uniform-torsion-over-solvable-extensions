import Q473Plus.Effect.PresentedEquality
import Q473Plus.Effect.ContactCode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K R : Type} [Field K] [CommRing R] [IsReduced R] [Algebra K R]
    [Encodable K] [DecidableEq K] {m : ℕ}
    (x : Fin m → R) (E : List (Formula K (Fin m))) (rel : relations x E)
    (P : Formula K (Fin m))

def symbolicLocalFormula : Formula K (Fin m) :=
  localFormulaScan (fun p => (presentedEquality x E rel p P).val)
    ⟨P,(presentedEquality x E rel P P).property.mpr rfl⟩

theorem symbolicLocalFormula_eq [DecidableEq R]
    (full : Algebra.adjoin K (Set.range x) = ⊤) :
    symbolicLocalFormula x E rel P = (localFormula x full (chartExpression x P)).val := by
  have eq : (fun p => (presentedEquality x E rel p P).val) =
      fun p => decide (chartExpression x p = chartExpression x P) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (presentedEquality x E rel p P).property
  have same (a b : Formula K (Fin m) → Bool) (ha : ∃ p, a p = true)
      (hb : ∃ p, b p = true) (e : a = b) :
      localFormulaScan a ha = localFormulaScan b hb := by
    subst b
    rfl
  exact same _ _ ⟨P,(presentedEquality x E rel P P).property.mpr rfl⟩
    ⟨P,decide_eq_true rfl⟩ eq

theorem symbolicLocalFormula_spec :
    chartExpression x (symbolicLocalFormula x E rel P) = chartExpression x P := by
  let check := fun p => (presentedEquality x E rel p P).val
  let decode := fun k => (Encodable.decode (α := Formula K (Fin m)) k).getD (.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp [decode]⟩
  have hit : ∃ p, check p = true := ⟨P,(presentedEquality x E rel P P).property.mpr rfl⟩
  exact (presentedEquality x E rel _ P).property.mp (certificate decode onto check hit).property

end Q473Plus.Effect.Payload
