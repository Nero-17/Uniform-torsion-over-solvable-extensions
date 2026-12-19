import Q473Plus.Effect.TranslationTest
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r m : ℕ}

def eachQuery (one : R) : {n : ℕ} → (Fin n → Query R I) → Query R I
  | 0, _ => .atom (.zero (.sub (.coeff one) (.coeff one)))
  | _+1, q => .both (q 0) (eachQuery one (q ∘ Fin.succ))

theorem eachQuery_spec (c : R → k) (one : R) (q : Fin m → Query R I) (x : I → Ω) :
    holds c (eachQuery one q) x ↔ ∀ i, holds c (q i) x := by
  induction m with
  | zero => simp [eachQuery,holds,Test.holds,Formula.poly]
  | succ m ih => rw [eachQuery,holds,ih,Fin.forall_fin_succ];rfl

def liftUnit (one : R) (a : Fin r → Fin r → I) : Query R I :=
  matrixExists r (.atom (matrixTest one (fun i j => Sum.inr (a i j)) (fun i j => Sum.inl (i,j))))

theorem liftUnit_spec (c : R → k) (one : R) (hone : c one = 1) (a : Fin r → Fin r → I)
    (x : I → Ω) :
    holds c (liftUnit one a) x ↔ IsUnit (Matrix.of fun i j => x (a i j)) := by
  simp only [liftUnit,matrixExists_spec,holds,matrixTest_spec c one hone,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨M,h⟩
    exact ⟨⟨_,M,h,mul_eq_one_comm.mp h⟩,rfl⟩
  · rintro ⟨M,h⟩
    exact ⟨M.inv,by rw [← h];exact M.val_inv⟩
end Q473Plus.Effect.Atlas.Query
