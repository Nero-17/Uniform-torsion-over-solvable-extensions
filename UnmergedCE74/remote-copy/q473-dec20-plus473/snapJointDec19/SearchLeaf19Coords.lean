import SearchLeaf19Charts

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r s t n : ℕ}

theorem inverse_chart_coords
    (q : Query K (Fin t ⊕ Fin p)) (e : (Fin r ⊕ Fin s) ≃ Fin t)
    (f : (Fin p → Ω) → (Fin r → Ω) → Fin s → Ω)
    (P : Fin n → (Fin p → Ω) → (Fin r → Ω) → Prop)
    (encode : ∀ (x : Fin p → Ω) (v : Fin t → Ω),
      (∀ j, f x (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) →
      (∃ j, P j x (fun a => v (e (.inl a)))) → holds id q (Sum.elim v x))
    {m : ℕ} (x : Fin p → Ω) (y : Fin m → Fin r → Ω)
    (inj : Function.Injective y) (mem : ∀ i, ∃ j, P j x (y i))
    (nz : ∀ i j, f x (y i) j ≠ 0) :
    ∃ (z : Fin p → Ω) (v : Fin m → Fin t → Ω), Function.Injective v ∧
      ∀ i, holds id q (Sum.elim (v i) z) := by
  let v : Fin m → Fin t → Ω := fun i a => inverseExtension (f x) (y i) (e.symm a)
  have proj (i : Fin m) : (fun a => v i (e (.inl a))) = y i := by
    funext a
    simp [v,inverseExtension]
  refine ⟨x,v,?_,?_⟩
  · intro i j eq
    apply inj
    exact (proj i).symm.trans ((congrArg (fun w : Fin t → Ω =>
      fun a : Fin r => w (e (.inl a))) eq).trans (proj j))
  · intro i
    apply encode
    · intro j
      rw [proj i]
      simpa [v,inverseExtension] using mul_inv_cancel₀ (nz i j)
    · rw [proj i]
      exact mem i

#print axioms inverse_chart_coords
end Q473Plus.Effect.FiniteProof.Leaf19
