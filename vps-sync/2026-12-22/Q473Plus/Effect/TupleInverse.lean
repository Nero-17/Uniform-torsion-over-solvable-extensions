import Q473Plus.Effect.TupleTransform
namespace Q473Plus.Effect.Atlas.Query
variable {Ω : Type} [Field Ω] {r t : ℕ}

theorem actTuple_mul (M N : Matrix (Fin r) (Fin r) Ω) (z : Fin t × Fin r → Ω) :
    actTuple M (actTuple N z) = actTuple (M*N) z := by
  funext i
  exact congrFun (Matrix.mulVec_mulVec (fun j => z (i.1,j)) M N) i.2

theorem actTuple_one (z : Fin t × Fin r → Ω) : actTuple 1 z = z := by
  funext i
  simp [actTuple]

theorem actTuple_bijective (M : (Matrix (Fin r) (Fin r) Ω)ˣ) :
    Function.Bijective (actTuple (t := t) M.val) := by
  have inv (A : (Matrix (Fin r) (Fin r) Ω)ˣ) (z : Fin t × Fin r → Ω) :
      actTuple A.inv (actTuple A.val z) = z := by rw [actTuple_mul,A.inv_val,actTuple_one]
  exact ⟨Function.LeftInverse.injective (inv M),Function.RightInverse.surjective (inv M⁻¹)⟩
end Q473Plus.Effect.Atlas.Query
