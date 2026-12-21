import SearchLeaf19Charts

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r s t n : ℕ}
  (q : Query K (Fin t ⊕ Fin p)) (e : (Fin r ⊕ Fin s) ≃ Fin t)
  (f : (Fin p → Ω) → (Fin r → Ω) → Fin s → Ω)
  (P : Fin n → (Fin p → Ω) → (Fin r → Ω) → Prop)

theorem inversePointRows163 {X : Type*}
    (encode : ∀ (z : Fin p → Ω) (v : Fin t → Ω),
      (∀ j, f z (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) →
      (∃ j, P j z (fun a => v (e (.inl a)))) → holds id q (Sum.elim v z))
    (z : Fin p → Ω) (y : X → Fin r → Ω)
    (inj : Function.Injective y) (mem : ∀ i, ∃ j, P j z (y i))
    (nz : ∀ i j, f z (y i) j ≠ 0) :
    ∃ (w : Fin p → Ω) (v : X → Fin t → Ω), Function.Injective v ∧
      ∀ i, holds id q (Sum.elim (v i) w) := by
  let v : X → Fin t → Ω := fun i a => inverseExtension (f z) (y i) (e.symm a)
  have proj (i : X) : (fun a => v i (e (.inl a))) = y i := by
    funext a
    simp [v,inverseExtension]
  refine ⟨z,v,?_,?_⟩
  · intro i j eq
    exact inj ((proj i).symm.trans ((congrArg (fun w : Fin t → Ω =>
      fun a : Fin r => w (e (.inl a))) eq).trans (proj j)))
  · intro i
    apply encode
    · intro j
      rw [proj i]
      simpa [v,inverseExtension] using mul_inv_cancel₀ (nz i j)
    · rw [proj i]
      exact mem i

theorem inverseFiniteRows163
    (decode : ∀ (z : Fin p → Ω) (v : Fin t → Ω), holds id q (Sum.elim v z) →
      (∀ j, f z (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) ∧
      ∃ j, P j z (fun a => v (e (.inl a))))
    (finite : ∀ j z, Finite {y // P j z y}) (z : Fin p → Ω) :
    Finite {v : Fin t → Ω // holds id q (Sum.elim v z)} := by
  classical
  let X := {v : Fin t → Ω // holds id q (Sum.elim v z)}
  let proj : X → Fin r → Ω := fun v i => v.val (e (.inl i))
  have mem (v : X) : ∃ j, P j z (proj v) := (decode z v.val v.property).2
  letI : ∀ j, Finite {y // P j z y} := fun j => finite j z
  let pack : X → Σ j, {y // P j z y} :=
    fun v => ⟨(mem v).choose,proj v,(mem v).choose_spec⟩
  apply Finite.of_injective pack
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

#print axioms inversePointRows163
#print axioms inverseFiniteRows163
end Q473Plus.Effect.FiniteProof.Leaf19
