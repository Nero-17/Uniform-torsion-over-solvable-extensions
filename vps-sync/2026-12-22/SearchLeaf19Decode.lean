import SearchLeaf19Geometric

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r s t n : ℕ}

theorem finite_decoded (q : Query K (Fin t ⊕ Fin p)) (e : (Fin r ⊕ Fin s) ≃ Fin t)
    (f : (Fin p → Ω) → (Fin r → Ω) → Fin s → Ω)
    (P : Fin n → (Fin p → Ω) → (Fin r → Ω) → Prop)
    (finite : ∀ j z, Finite {y // P j z y})
    (decode : ∀ (z : Fin p → Ω) (v : Fin t → Ω), holds id q (Sum.elim v z) →
      (∀ j, f z (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) ∧
      ∃ j, P j z (fun a => v (e (.inl a))))
    (z : Fin p → Ω) : Finite {v : Fin t → Ω // holds id q (Sum.elim v z)} := by
  let T := {v : Fin t → Ω // holds id q (Sum.elim v z)}
  let pr : T → Fin r → Ω := fun v a => v.val (e (.inl a))
  have hi : Function.Injective pr := by
    intro v w h
    apply Subtype.ext
    funext i
    obtain ⟨a,rfl⟩ := e.surjective i
    cases a with
    | inl a => exact congrFun h a
    | inr j =>
      have hv : f z (pr v) j * v.val (e (.inr j)) = 1 :=
        (decode z v.val v.property).1 j
      have hw : f z (pr w) j * w.val (e (.inr j)) = 1 :=
        (decode z w.val w.property).1 j
      rw [h] at hv
      have hn : f z (pr w) j ≠ 0 := by
        intro hz
        rw [hz,zero_mul] at hw
        exact zero_ne_one hw
      exact mul_left_cancel₀ hn (hv.trans hw.symm)
  haveI : ∀ j, Finite {y // P j z y} := fun j => finite j z
  choose tag mem using fun v : T => (decode z v.val v.property).2
  let code : T → Σ j, {y // P j z y} := fun v => ⟨tag v,pr v,mem v⟩
  apply Finite.of_injective code
  intro v w h
  exact hi (congrArg (fun a : Σ j, {y // P j z y} => a.2.val) h)

#print axioms finite_decoded
end Q473Plus.Effect.FiniteProof.Leaf19
