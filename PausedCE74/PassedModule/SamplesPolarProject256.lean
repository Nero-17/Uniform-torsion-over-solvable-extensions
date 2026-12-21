import SamplesInverse163
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r s t n : ℕ}
  (q : Query K (Fin t ⊕ Fin p)) (e : (Fin r ⊕ Fin s) ≃ Fin t)
  (f : (Fin p → Ω) → (Fin r → Ω) → Fin s → Ω)
  (P : Fin n → (Fin p → Ω) → (Fin r → Ω) → Prop)

theorem polarProject256
    (decode : ∀ (z : Fin p → Ω) (v : Fin t → Ω), holds id q (Sum.elim v z) →
      (∀ j, f z (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) ∧
      ∃ j, P j z (fun a => v (e (.inl a))))
    (z : Fin p → Ω) :
    Nonempty ({v : Fin t → Ω // holds id q (Sum.elim v z)} ↪ (Σ j, {y // P j z y})) := by
  classical
  let X := {v : Fin t → Ω // holds id q (Sum.elim v z)}
  let proj : X → Fin r → Ω := fun v i => v.val (e (.inl i))
  have mem (v : X) : ∃ j, P j z (proj v) := (decode z v.val v.property).2
  let pack : X → Σ j, {y // P j z y} :=
    fun v => ⟨(mem v).choose,proj v,(mem v).choose_spec⟩
  refine ⟨⟨pack,?_⟩⟩
  intro v w eq
  have he : proj v = proj w :=
    congrArg (fun a : Σ j, {y // P j z y} => a.2.val) eq
  apply Subtype.ext
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl a => exact congrFun he a
  | inr j =>
    have hv : f z (proj v) j * v.val (e (.inr j)) = 1 := (decode z v.val v.property).1 j
    have hw : f z (proj w) j * w.val (e (.inr j)) = 1 := (decode z w.val w.property).1 j
    rw [he] at hv
    have hn : f z (proj w) j ≠ 0 := by
      intro h
      rw [h,zero_mul] at hw
      exact zero_ne_one hw
    exact mul_left_cancel₀ hn (hv.trans hw.symm)


#print axioms polarProject256
end Q473Plus.Effect.FiniteProof.Leaf19
