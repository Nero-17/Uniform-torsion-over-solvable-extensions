import SearchRootBatchCount
import CommonCodeExtend
namespace Q473Plus.Effect.FiniteProof
open Degree Extend19 SearchProgramRoot
variable {K I α : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ)
    (inner : α → ℕ → Prop)

theorem nativeRootOccurs_inl_iff (i : I) (j : Fin D) (m : ℕ) :
    nativeRootOccurs E D inner (.inl (label (i,j))) m ↔
      fibreOccurs (fun _ : Unit => K) (fun _ => rootEquations (E i) (j.val+1))
        (fun _ => [separableOpen K (J i) (j.val+1)]) () m := by
  simp [nativeRootOccurs]

theorem nativeRootCode (i : I) (j : Fin D) [DecidableEq (J i)] {γ : Type}
    (eqs neq : γ → List (EquationCode (Fin (j.val+1) ⊕ J i × Fin (j.val+1))))
    (F : γ → Type) [∀ x, Field (F x)] (c : ∀ x, ℕ → F x)
    (a : γ) (f : K →+* F a)
    (he : (eqs a).map (decodeEquation (c a)) =
      (rootEquations (E i) (j.val+1)).map (MvPolynomial.map f))
    (hn : (neq a).map (decodeEquation (c a)) =
      [MvPolynomial.map f (separableOpen K (J i) (j.val+1))])
    (m : ℕ) (h : nativeRootOccurs E D inner (.inl (label (i,j))) m) :
    codedOccurs eqs neq F c a m := by
  obtain ⟨base,s,rfl,hs⟩ := (nativeRootOccurs_inl_iff E D inner i j m).mp h
  refine ⟨f ∘ base,s.map (coords f),(Finset.card_map _).symm,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  have e : Sum.elim (f ∘ base) (coords f x) = coords f (Sum.elim base x) := by
    funext z
    cases z <;> rfl
  change satisfies ((eqs a).map (decodeEquation (c a)))
    ((neq a).map (decodeEquation (c a))) (Sum.elim (f ∘ base) (coords f x))
  rw [he,hn,e]
  exact preserve f (rootEquations (E i) (j.val+1))
    [separableOpen K (J i) (j.val+1)] _ (hs x hx)
#print axioms nativeRootCode
end Q473Plus.Effect.FiniteProof
