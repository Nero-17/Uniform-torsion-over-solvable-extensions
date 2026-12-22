import SearchLeaf19RootHit
import CommonLayerCheck

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19
variable {I β ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r : ℕ}

def opensList (enc : ℕ → K) : List (EquationCode I) → Query K I
  | [] => .atom (.zero (.coeff 0))
  | q :: G => .both (rowNeg 1 (.atom (.zero (equation 0 1 enc q)))) (opensList enc G)

theorem opensList_spec (enc : ℕ → K) (G : List (EquationCode I)) (x : I → Ω) :
    holds id (opensList enc G) x ↔
      ∀ q ∈ G.map (decodeEquation enc), MvPolynomial.aeval x q ≠ 0 := by
  induction G with
  | nil => simp [opensList,holds,Test.holds,Formula.poly]
  | cons q G ih =>
    rw [opensList,holds,rowNeg_spec id (1 : K) rfl,ih]
    simp [holds,Test.holds,equation_spec (0 : K) 1 enc id rfl rfl q]

def tableQuery (enc : ℕ → K) (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (E G : List (EquationCode (β ⊕ ι))) : Query K (Fin r ⊕ Fin p) :=
  rename (Sum.elim (fun j => Sum.inr (b j)) (fun j => Sum.inl (e j)))
    (.both (equations (0 : K) 1 enc E) (opensList enc G))

theorem tableQuery_spec (enc : ℕ → K) (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (E G : List (EquationCode (β ⊕ ι))) (a : Fin p → Ω) (v : Fin r → Ω) :
    holds id (tableQuery enc b e E G) (Sum.elim v a) ↔
      (∀ q ∈ E.map (decodeEquation enc),
        MvPolynomial.aeval (Sum.elim (a ∘ b) (v ∘ e)) q = 0) ∧
      (∀ q ∈ G.map (decodeEquation enc),
        MvPolynomial.aeval (Sum.elim (a ∘ b) (v ∘ e)) q ≠ 0) := by
  rw [tableQuery,holds_rename]
  have heq : (Sum.elim v a) ∘
      (Sum.elim (fun j => Sum.inr (b j)) (fun j => Sum.inl (e j))) =
      Sum.elim (a ∘ b) (v ∘ e) := by
    funext i
    cases i <;> rfl
  rw [heq]
  exact and_congr (equations_spec (0 : K) 1 enc id rfl rfl E _)
    (opensList_spec enc G _)

theorem table_sound (enc : ℕ → K) (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (E G : List (EquationCode (β ⊕ ι))) (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds id q (Empty.elim : Empty → Ω))
    (d : ℕ) (ok : solve (fibreLeaf 1 (tableQuery enc b e E G) d) = true)
    (m : ℕ) (occ : ∃ (base : β → K) (s : Finset (ι → K)), m = s.card ∧
      ∀ x ∈ s, satisfies (E.map (decodeEquation enc)) (G.map (decodeEquation enc))
        (Sum.elim base x)) : m ≤ d := by
  obtain ⟨a,s,rfl,hs⟩ := occ
  let u : Fin s.card ≃ ↥s :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥s = s.card by simp)).symm
  let v : Fin s.card → Fin r → Ω := fun i j => algebraMap K Ω ((u i).val (e.symm j))
  let z : Fin p → Ω := fun j => algebraMap K Ω (a (b.symm j))
  refine fibreLeaf_sound id (1 : K) rfl solve correct _ d ok z v ?_ ?_
  · intro i k h
    apply u.injective
    apply Subtype.ext
    funext j
    apply (algebraMap K Ω).injective
    simpa only [v,Equiv.symm_apply_apply] using congrFun h (e j)
  · intro i
    have h : Sum.elim (z ∘ b) (v i ∘ e) =
        algebraMap K Ω ∘ Sum.elim a (u i).val := by
      funext j
      cases j <;> simp [v,z]
    rw [tableQuery_spec,h]
    have hi := hs _ (u i).property
    constructor
    · intro q hq
      rw [sample_eval,hi.1 q hq,map_zero]
    · intro q hq
      rw [sample_eval]
      intro heq
      exact hi.2 q hq ((algebraMap K Ω).injective (heq.trans (map_zero _).symm))

#print axioms table_sound
end Q473Plus.Effect.FiniteProof.Leaf19
