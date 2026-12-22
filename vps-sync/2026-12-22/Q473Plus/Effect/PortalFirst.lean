import Q473Plus.Effect.PortalCode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {l : ℕ}

def portalPredicate [DecidableEq S] (x : Fin l → S) (u w : S)
    (z : ℕ × Formula K (Fin l)) := decide (chartExpression x z.2 = w * u^z.1)

def portalScan [Encodable K] (check : ℕ × Formula K (Fin l) → Bool)
    (hit : ∃ z, check z = true) : ℕ × Formula K (Fin l) := by
  let decode := fun k => (Encodable.decode (α := ℕ × Formula K (Fin l)) k).getD (0,.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  exact (certificate decode onto check hit).val

theorem portalCheck_agrees [DecidableEq S] [Encodable K] (x : Fin l → S) (B : Subalgebra K S)
    (coord : B = Algebra.adjoin K (Set.range x)) (u : B) (nu : (u : S) ≠ 0)
    (w : S) (hw : w ∈ openRing B u) (check : ℕ × Formula K (Fin l) → Bool)
    (eq : check = portalPredicate x (u : S) w) :
    ∃ hit : ∃ z, check z = true,
      let z := portalScan check hit
      (portalCode x B coord u nu w hw).1 = z.1 ∧
      (portalCode x B coord u nu w hw).2.val =
        .mul z.2 (expressionCode x u.val (by rw [← coord]; exact u.property)).val := by
  subst check
  have hit : ∃ z, portalPredicate (K := K) x (u : S) w z = true := by
    obtain ⟨m,hm⟩ := (clear_principal B _ u.property nu w hw).exists
    obtain ⟨a,ha⟩ := expressionCode x _ (show w * (u : S)^m ∈ Algebra.adjoin K (Set.range x) by
      rw [← coord]; exact hm)
    exact ⟨(m,a),decide_eq_true ha⟩
  exact ⟨hit,rfl,rfl⟩
end Q473Plus.Effect.Payload

