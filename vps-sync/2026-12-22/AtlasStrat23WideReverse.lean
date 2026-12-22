import SearchLeaf19Radical
import SearchLeaf19Recover
import SearchLeaf19Wide

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload MvPolynomial
variable {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem wideReverseProduct (x : β → Ω) (G : List (MvPolynomial β K))
    (h : aeval x G.prod ≠ 0) : ∀ q ∈ G, aeval x q ≠ 0 := by
  induction G with
  | nil => simp
  | cons g L ih =>
    rw [List.prod_cons,map_mul] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact left_ne_zero_of_mul h
    · exact ih (right_ne_zero_of_mul h) q hq

theorem reverseTableDim [Finite ι] {p r : ℕ} (enc : ℕ → K)
    (b : β ≃ Fin p) (e : ι ≃ Fin r) (E G : List (EquationCode (β ⊕ ι)))
    (fin : ∀ a : Fin p → Ω,
      Finite {v : Fin r → Ω // holds id (tableQuery enc b e E G) (Sum.elim v a)})
    (y : β → Ω) : Ring.KrullDimLE 0 (MvPolynomial (Option ι) Ω ⧸ Ideal.span
      (fibre_equations (E.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod y)) := by
  apply finite_dim_of_points
  apply finite_inverse_fibre
  let S := {x : ι → Ω //
    (∀ q ∈ E.map (decodeEquation enc), aeval (Sum.elim y x) q = 0) ∧
    aeval (Sum.elim y x) (G.map (decodeEquation enc)).prod ≠ 0}
  let T := {v : Fin r → Ω // holds id (tableQuery enc b e E G) (Sum.elim v (y ∘ b.symm))}
  haveI : Finite T := fin _
  let f : S → T := fun x => ⟨x.val ∘ e.symm,by
    apply (tableQuery_spec enc b e E G (y ∘ b.symm) (x.val ∘ e.symm)).mpr
    have h₁ : (y ∘ b.symm) ∘ b = y := by funext i; simp
    have h₂ : (x.val ∘ e.symm) ∘ e = x.val := by funext i; simp
    rw [h₁,h₂]
    exact ⟨x.property.1, wideReverseProduct _ _ x.property.2⟩⟩
  apply Finite.of_injective f
  intro x z h
  apply Subtype.ext
  funext i
  have eq : x.val (e.symm (e i)) = z.val (e.symm (e i)) := congrFun (congrArg Subtype.val h) (e i)
  simpa using eq

theorem wideTableZeroOfFinite {I : Type} (J : I → Type) (D : ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (x : WidthKey I D) (a : wideTables J x) {p r : ℕ}
    (b : baseIndex x ≃ Fin p) (e : pointIndex J x ≃ Fin r)
    (fin : ∀ y : Fin p → AlgebraicClosure (F a.1),
      Finite {v : Fin r → AlgebraicClosure (F a.1) // holds id
        (tableQuery (layerCoeff F cs f N a.1) b e a.2.1 a.2.2) (Sum.elim v y)}) :
    wideTableZero J D F cs f N x a := by
  haveI : Finite (pointIndex J x) := Finite.of_injective _ e.injective
  exact reverseTableDim _ b e _ _ fin

#print axioms wideTableZeroOfFinite
end Q473Plus.Effect.FiniteProof.Leaf19
