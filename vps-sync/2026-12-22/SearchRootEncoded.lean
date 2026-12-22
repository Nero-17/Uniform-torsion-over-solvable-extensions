import SearchRootEntry
import SearchRootResidue
import SearchRootOpen
namespace Q473Plus.Effect.FiniteProof
open SearchProgramRoot Extend19 Degree
variable {I : Type} {D : ℕ} (J : I → Type)

abbrev RootWidth (x : I × Fin D) := Fin (x.2.val+1) ⊕ J x.1 × Fin (x.2.val+1)
abbrev RootTables (x : I × Fin D) :=
  List (EquationCode (RootWidth J x)) × List (EquationCode (RootWidth J x))

def encodeRoot (E : ∀ i, List (EquationCode (J i))) (mul : ℕ → ℕ → ℕ)
    (nat sgn : ℕ → ℕ) (x : I × Fin D) : RootTables J x :=
  (equationsU mul (nat 1) (sgn 1) (x.2.val+1) (E x.1),
    [openU (J x.1) mul nat sgn (x.2.val+1)])

variable {K : Type} [Field K] [CharZero K] [Encodable I] [∀ i, Finite (J i)]
  [∀ i, DecidableEq (J i)]

def rootTableOccurs (c : ℕ → K) (t : Σ x : I × Fin D, RootTables J x) (m : ℕ) : Prop :=
  codedOccurs (fun _ : Unit => t.2.1) (fun _ => t.2.2)
    (fun _ => K) (fun _ => c) () m

def tableChoice (E : ∀ i, List (EquationCode (J i))) (mul : ℕ → ℕ → ℕ)
    (nat sgn : ℕ → ℕ) (x : I × Fin D) : Σ y : I × Fin D, RootTables J y :=
  ⟨x,encodeRoot J E mul nat sgn x⟩

theorem encodedEqn (E : ∀ i, List (EquationCode (J i))) (c : ℕ → K)
    (mul : ℕ → ℕ → ℕ) (nat sgn : ℕ → ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (hn : ∀ i, c (nat i) = i)
    (hs : ∀ i, c (sgn i) = (-1)^i) (n : ℕ) (b : Σ x : I × Fin D, RootTables J x)
    (hb : nativeEntry (tableChoice J E mul nat sgn) n = some b) (m : ℕ)
    (h : nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D
      (rootTableOccurs (D := D) J c) (.inl n) m) : rootTableOccurs J c b m := by
  refine nativeEqn _ _ _ ?_ n b hb m h
  rintro ⟨i,j⟩ k hk
  have ef : (⇑(MvPolynomial.map (RingHom.id K)) :
      MvPolynomial (Fin (j.val+1) ⊕ J i × Fin (j.val+1)) K →
        MvPolynomial (Fin (j.val+1) ⊕ J i × Fin (j.val+1)) K) = id := by
    funext p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add,hp,hq,id_eq]
    | mul_X p i hp => simp only [map_mul,hp,MvPolynomial.map_X,id_eq]
  refine nativeRootCode (fun i => (E i).map (decodeEquation c)) D (rootTableOccurs (D := D) J c) i j
    (fun _ : Unit => (encodeRoot J E mul nat sgn (i,j)).1)
    (fun _ => (encodeRoot J E mul nat sgn (i,j)).2)
    (fun _ => K) (fun _ => c) () (RingHom.id K) ?_ ?_ k hk
  · simp [encodeRoot,decodeEquationsU c mul (nat 1) (sgn 1) (j.val+1) hm
      (by simp [hn]) (by simp [hs]),ef]
  · simp [encodeRoot,decodeOpenU c mul nat sgn hm hn hs,ef]

#print axioms encodedEqn
end Q473Plus.Effect.FiniteProof
