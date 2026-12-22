import SearchLeaf19Root
import SearchLeaf19Ideal
import SearchLeaf19Geometric

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Degree
variable {K Ω R J : Type} [Field K] [Field Ω] [Algebra K Ω] {d r : ℕ}

def runCutLeaf (zero one : R) (enc : ℕ → R) (e : J × Fin d ≃ Fin r)
    (E : List (EquationCode (Fin d ⊕ J × Fin d))) (g : EquationCode (Fin d ⊕ J × Fin d))
    (solve : Query R Empty → Bool) (b : ℕ) : Bool :=
  solve (fibreLeaf one (rootQuery zero one enc e E g) b)

variable [Finite J] (zero one : R) (enc : ℕ → R) (c : R → K)
    (hz : c zero = 0) (ho : c one = 1) (e : J × Fin d ≃ Fin r)
    (E : List (EquationCode (Fin d ⊕ J × Fin d))) (g : EquationCode (Fin d ⊕ J × Fin d))
    (L : List (MvPolynomial J K))
    (he : E.map (decodeEquation (c ∘ enc)) = rootEquations L d)
    (hg : decodeEquation (c ∘ enc) g = separableOpen K J d)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))

include hz ho he hg correct in
theorem cutLeaf_sound {b m : ℕ}
    (yes : runCutLeaf zero one enc e E g solve b = true)
    (occ : (cutRanked {p | p ∈ L} d).family.occurs m) : m ≤ b := by
  obtain ⟨a,v,inj,mem⟩ := cut_coords (Ω := Ω) zero one enc c hz ho e E g L he hg occ
  exact fibreLeaf_sound c one ho solve correct _ b yes a v inj mem

include hz ho he hg in
theorem cutLeaf_finite
    (dim : ∀ a : Fin d → Ω, Ring.KrullDimLE 0
      (MvPolynomial (Option (J × Fin d)) Ω ⧸
        Ideal.span (fibre_equations (rootEquations L d) (separableOpen K J d) a)))
    (a : Fin d → Ω) :
    Finite {v : Fin r → Ω // holds c (rootQuery zero one enc e E g) (Sum.elim v a)} := by
  let S := {v : Fin r → Ω // holds c (rootQuery zero one enc e E g) (Sum.elim v a)}
  let T := {x : J × Fin d → Ω //
    (∀ p ∈ rootEquations L d, MvPolynomial.aeval (Sum.elim a x) p = 0) ∧
    MvPolynomial.aeval (Sum.elim a x) (separableOpen K J d) ≠ 0}
  haveI : Finite T := finite_open_fibre _ _ a (dim a)
  let f : S → T := fun v => ⟨v.val ∘ e, by
    have hm := (rootQuery_spec zero one enc c hz ho e E g a v.val).mp v.property
    rwa [he,hg] at hm⟩
  apply Finite.of_injective f
  intro v w eq
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun (congrArg Subtype.val eq) j

theorem cutLeaf_hit [Infinite Ω] [IsAlgClosed Ω]
    (encK : ℕ → K)
    (hE : E.map (decodeEquation encK) = rootEquations L d)
    (hG : decodeEquation encK g = separableOpen K J d)
    (run : Query K Empty → Bool)
    (ok : ∀ q, run q = true ↔ holds id q (Empty.elim : Empty → Ω))
    (dim : ∀ a : Fin d → Ω, Ring.KrullDimLE 0
      (MvPolynomial (Option (J × Fin d)) Ω ⧸
        Ideal.span (fibre_equations (rootEquations L d) (separableOpen K J d) a))) :
    ∃ b, runCutLeaf (0 : K) 1 encK e E g run b = true :=
  geometric_leaf _ (cutLeaf_finite (0 : K) 1 encK id rfl rfl e E g L hE hG dim) run ok

#print axioms cutLeaf_sound
#print axioms cutLeaf_hit
end Q473Plus.Effect.FiniteProof.Leaf19
