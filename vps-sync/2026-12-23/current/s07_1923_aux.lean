import Mathlib

namespace Q473.PowerTorsion1923

/-- Here T is the torsion of one factor, E its scalar extension, and
e the coordinate identification from the chosen basis of L over k.
The same eigenvector gives both the subgroup and its action formula. -/
theorem transport_line
    {k L E T G : Type*} [Field k] [Field L]
    [AddCommGroup E] [Module k E] [Module L E]
    [AddCommGroup T] [Module k T] {r : ℕ}
    (e : E ≃ₗ[k] (Fin r → T))
    (ρ : G → E →ₗ[L] E) (τ : G → T → T)
    (intertwine : ∀ g x i, e (ρ g x) i = τ g (e x i))
    (χ : G → L) (v : E) (hv : v ≠ 0)
    (eig : ∀ g, ρ g v = χ g • v) :
    ∃ W : AddSubgroup (Fin r → T),
      (∀ y, y ∈ W ↔ ∃ a : L, e (a • v) = y) ∧
      e v ∈ W ∧ e v ≠ 0 ∧
      (∀ g y, y ∈ W → (fun i => τ g (y i)) ∈ W) ∧
      (∀ g (a : L), (fun i => τ g (e (a • v) i)) = e ((a * χ g) • v)) := by
  let W : AddSubgroup (Fin r → T) :=
    { carrier := {y | ∃ a : L, e (a • v) = y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by rw [add_smul, map_add]⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨-a, by rw [neg_smul, map_neg]⟩ }
  have act (g : G) (a : L) :
      (fun i => τ g (e (a • v) i)) = e ((a * χ g) • v) := by
    funext i
    change τ g (e (a • v) i) = _
    rw [← intertwine, map_smul, eig, mul_smul]
  refine ⟨W, fun _ => Iff.rfl, ⟨1, by rw [one_smul]⟩, ?_, ?_, act⟩
  · intro h
    exact hv (e.injective (h.trans (map_zero e).symm))
  · intro g y hy
    change ∃ a : L, e (a • v) = y at hy
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a * χ g, (act g a).symm⟩

end Q473.PowerTorsion1923
