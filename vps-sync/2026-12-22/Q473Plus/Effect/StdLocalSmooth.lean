import Q473Plus.Effect.StdJacobian
import Q473Plus.Effect.StdLocalQuery
import Q473Plus.Effect.StdLocalRecode
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t r p m : ℕ}
def stdLocalSmooth (one : R) (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (m : ℕ) : Query R (Fin p) :=
  .all r (.imp (.atom (.neg (matrixAll one fun i : Fin r => .zero (.var (.inl i)))))
    (.imp ((coneQuery one g).recode Formula.coeff
      (Sum.elim (fun i => .var (.inr i)) (fun i => .var (.inl i.2))))
      (jacChoices one fun rows : Fin m → Fin t =>
        jacChoices one fun cols : Fin m → Fin r =>
          .both (.atom (.neg (.zero (jacMinor one g rows cols))))
            (chartAll one fun i => localMemberTest one (fun j => localRecode (g (rows j))) (localRecode (g i))))))

set_option maxHeartbeats 1500000 in
theorem stdLocalSmooth_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R) (hc : c one = 1)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (m : ℕ) (x : Fin p → Ω) :
    holds c (stdLocalSmooth one g m) x ↔ ∀ u : Fin r → Ω, u ≠ 0 →
      holds c (coneQuery one g) (Sum.elim x (fun j => u j.2)) →
      ∃ (rows : Fin m → Fin t) (cols : Fin m → Fin r),
        (Matrix.of fun i j => aeval (fun z : Fin 1 × Fin r => u z.2)
          (pderiv (0,cols j) ((g (rows i)).poly (familyCoeff c x)))).det ≠ 0 ∧
        ∀ i, ∃ s : MvPolynomial (Fin r) Ω, eval u s ≠ 0 ∧
          s * MvPolynomial.rename Prod.snd ((g i).poly (familyCoeff c x)) ∈
            Ideal.span (Set.range fun j => MvPolynomial.rename Prod.snd ((g (rows j)).poly (familyCoeff c x))) := by
  rw [stdLocalSmooth,holds]
  apply forall_congr'
  intro u
  rw [holds,holds,Test.holds,matrixAll_spec,holds]
  apply imp_congr
  · simp [Test.holds,Formula.poly,funext_iff]
  rw [Query.recode_spec c c _ _ _ (by intro b; simp [Formula.poly])]
  have e : (fun i : Fin p ⊕ Fin 1 × Fin r => aeval (Sum.elim u x)
      (((Sum.elim (fun j => Formula.var (Sum.inr j))
        (fun j : Fin 1 × Fin r => Formula.var (Sum.inl j.2))) i).poly c)) =
      Sum.elim x (fun j : Fin 1 × Fin r => u j.2) := by
    funext i
    cases i <;> simp [Formula.poly]
  rw [e]
  apply imp_congr Iff.rfl
  simp only [jacChoices_spec,holds,Test.holds,jacMinor_eval c one hc,ne_eq,chartAll_spec,localMemberTest_spec ref c one hc,localRecode_poly]

end Q473Plus.Effect.Atlas.Query


