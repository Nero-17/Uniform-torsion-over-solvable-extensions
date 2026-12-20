import SearchRootNativeCode
namespace Q473Plus.Effect.FiniteProof
open SearchProgramRoot Extend19 Degree
variable {I α : Type} [Encodable I] {D : ℕ}

def nativeEntry (choose : I × Fin D → α) (n : ℕ) : Option α :=
  (readRoot I D n).map choose

theorem nativeInitial (choose : I × Fin D → α) (good : α → Prop)
    (hg : ∀ x, good (choose x)) (i : I) (j : Fin D) :
    ∃ b, nativeEntry choose (label (i,j)) = some b ∧ good b :=
  ⟨choose (i,j),by simp [nativeEntry],hg _⟩

theorem nativeEqn {K : Type} [Field K] [CharZero K]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (inner : α → ℕ → Prop)
    (choose : I × Fin D → α)
    (map : ∀ x m, nativeRootOccurs E D inner (.inl (label x)) m → inner (choose x) m)
    (n : ℕ) (b : α) (h : nativeEntry choose n = some b) (m : ℕ)
    (occ : nativeRootOccurs E D inner (.inl n) m) : inner b m := by
  obtain ⟨x,hx,hm⟩ := occ
  rw [nativeEntry,hx,Option.map_some] at h
  cases Option.some.inj h
  exact map x m ⟨x,read_label x,hm⟩

#print axioms nativeEqn
end Q473Plus.Effect.FiniteProof
