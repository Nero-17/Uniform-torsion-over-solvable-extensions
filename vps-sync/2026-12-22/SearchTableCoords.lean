import SearchTableWords
namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Encodable K] [DecidableEq L] {m : ℕ}

def tableCoordinates (b : Module.Basis (Fin m) K L) (w : Fin m → L) (hw : w = ⇑b) (y : L) :
    {v : Fin m → K // ∀ i, v i = b.repr y i} := by
  let decode := fun n => (Encodable.decode (α := Fin m → K) n).getD 0
  have onto : Function.Surjective decode := fun a => ⟨Encodable.encode a,by simp [decode]⟩
  let check := fun v : Fin m → K => decide ((∑ i, v i • w i) = y)
  have hit : ∃ v, check v = true :=
    ⟨fun i => b.repr y i,decide_eq_true (by rw [hw]; exact b.sum_repr y)⟩
  let t := certificate decode onto check hit
  have eq : t.val = b.equivFun y := by
    apply b.equivFun.symm.injective
    rw [b.equivFun.symm_apply_apply, Module.Basis.equivFun_symm_apply]
    have he : (∑ i, t.val i • w i) = y := of_decide_eq_true t.property
    rw [hw] at he
    exact he
  exact ⟨t.val,fun i => congrFun eq i⟩

def basisEquations (b : Module.Basis (Fin m) K L) (w : Fin m → L) (hw : w = ⇑b) :
    List (Formula K (Fin m)) :=
  tableEquations (tableCoordinates b w hw 1).val
    (fun i j => (tableCoordinates b w hw (w i * w j)).val)

end Q473Plus.Effect.FiniteProof
