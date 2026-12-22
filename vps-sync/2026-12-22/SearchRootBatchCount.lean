import SearchRootOccurs
import SearchProgramBatchJoin
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {K I α : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ)
    (inner : α → ℕ → Prop)

def nativeRootOccurs : ℕ ⊕ α → ℕ → Prop
  | .inr x,m => inner x m
  | .inl n,m =>
    ∃ x : I × Fin D, readRoot I D n = some x ∧
      fibreOccurs (fun _ : Unit => K) (fun _ => rootEquations (E x.1) (x.2.val+1))
        (fun _ => [separableOpen K (J x.1) (x.2.val+1)]) () m

theorem nativeRootSame (n : ℕ) (a : Ranked K)
    (ha : rootFamily (fun i => {p | p ∈ E i}) D n = some a)
    (m : ℕ) (hm : a.family.occurs m) :
    nativeRootOccurs E D inner (.inl n) m := by
  obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact ⟨x,hx,cutFibreOccurs (E x.1) _ m hm⟩

theorem nativeRootCount [Fintype I] [DecidableEq α] [Encodable α]
    (l : List I) (allI : ∀ i, i ∈ l)
    (verify : ℕ ⊕ α → Instruction (ℕ ⊕ α) → ℕ → Bool)
    (good : ℕ ⊕ α → Prop) (rank : ℕ ⊕ α → ℕ × ℕ)
    (step : ∀ x, good x → Preparation verify good rank (rank x) x)
    (initial : ∀ i (j : Fin D), good (.inl (label (i,j))))
    (safe : ∀ x u t, verify x u t = true → ∀ k, nativeRootOccurs E D inner x k →
      sampleCheck (nativeRootOccurs E D inner) k u)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points {p | p ∈ E i} L) → Y) (cover : Function.Surjective chart) :
    let start : ∀ x ∈ (labels l D).map (Sum.inl : ℕ → ℕ ⊕ α), good x := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
      exact initial i j
    Finite Y ∧ Nat.card Y ≤ batchProgramBound (batchRoot (I := I) Sum.inl D) D
      (post (parseCode verify)
        (preparationBatchTicket verify good rank step ((labels l D).map Sum.inl) start).val []) := by
  intro start
  exact batchPreparedCount Sum.inl D (fun i => {p | p ∈ E i}) l allI verify good rank step
    start (nativeRootOccurs E D inner) (nativeRootSame E D inner) safe hd chart cover

#print axioms nativeRootCount
end Q473Plus.Effect.FiniteProof
