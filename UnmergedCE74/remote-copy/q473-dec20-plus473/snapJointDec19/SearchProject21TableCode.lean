import SearchProject21Current
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

private def finFunCode {B : Type} [Encodable B] : (n : ℕ) → Encodable (Fin n → B)
  | 0 => Encodable.ofLeftInverse (fun _ => ()) (fun _ => Fin.elim0)
      (fun g => funext fun i => Fin.elim0 i)
  | n+1 => by
    letI := finFunCode (B := B) n
    exact Encodable.ofLeftInverse (fun g : Fin (n+1) → B => (g 0, fun i : Fin n => g i.succ))
      (fun v => Fin.cases v.1 v.2)
      (fun g => funext fun i => Fin.cases rfl (fun _ => rfl) i)

def slotFunCode {A B : Type} {n : ℕ} (e : A ≃ Fin n) [Encodable B] :
    Encodable (A → B) :=
  letI := finFunCode (B := B) n
  Encodable.ofEquiv _ (Equiv.arrowCongr e (Equiv.refl B))

def slotEquivCode {A B : Type} {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m) :
    Encodable (A ≃ B) := by
  letI := finFunCode (B := Fin m) n
  letI := finFunCode (B := Fin n) m
  let T := {p : (Fin n → Fin m) × (Fin m → Fin n) //
    (∀ i, p.2 (p.1 i) = i) ∧ (∀ j, p.1 (p.2 j) = j)}
  letI : Encodable (Fin n ≃ Fin m) := Encodable.ofEquiv T
    { toFun := fun v => ⟨(v, v.symm), v.left_inv, v.right_inv⟩
      invFun := fun p => ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Encodable.ofLeftInverse (fun v : A ≃ B => (e.symm.trans v).trans f)
    (fun v => (e.trans v).trans f.symm) (fun v => by ext x; simp)

def projectedTableCode {I : Type} (J : I → Type) [Encodable I] {D : ℕ}
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (a : wideNode J D) : Encodable (ProjectedTable J a) := by
  letI : ∀ x : WidthKey I D, Encodable (baseIndex x) := fun x => Encodable.ofEquiv _ (eB x)
  letI : ∀ x : WidthKey I D, Encodable (pointIndex J x) := fun x => Encodable.ofEquiv _ (eX x)
  letI : ∀ x : WidthKey I D, Encodable (pointIndex J x ≃ pointIndex J a.1) :=
    fun x => slotEquivCode (eX x) (eX a.1)
  exact Encodable.ofEquiv (Σ x : WidthKey I D, (pointIndex J x ≃ pointIndex J a.1) ×
    List (EquationCode (baseIndex x ⊕ pointIndex J x)) ×
    List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    { toFun := fun v => ⟨v.key,v.idx,v.eqs,v.neq⟩
      invFun := fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Q473Plus.Effect.FiniteProof.Project19
