import AtlasSection22Principal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L R S F : Type} [Field K] [Field L] [CommRing R] [CommRing S] [Field F]
    [Algebra K L] [Algebra L R] [Algebra R S] [Algebra L S] [Algebra L F] {b c m : ℕ}
def principalNum23 (u : Formula K (Fin b ⊕ Fin c)) :
    Fin (b+1) → Formula K (Fin b ⊕ Fin c) :=
  Fin.cons (.coeff 1) (fun i => .mul (.var (.inl i)) u)

theorem principalFraction23 (z : Fin c → L) (u : Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (y : Fin (b+1) → S)
    (succ : ∀ j : Fin b, y j.succ = algebraMap R S (x j))
    (inv : y 0 * algebraMap R S (chartExpression x (specializeGraphParameter z u)) = 1)
    (φ : S →ₐ[L] F) (f : Fin m → Fin (b+1)) :
    let ev := fun p : Formula K (Fin b ⊕ Fin c) =>
      φ (algebraMap R S (chartExpression x (specializeGraphParameter z p)))
    ev u ≠ 0 ∧ φ (y 0) = (ev u)⁻¹ ∧
    (∀ j, φ (y j) = ev (principalNum23 u j) / ev u) ∧
    (∀ k, φ (y (f k)) = ev (principalNum23 u (f k)) / ev u) := by
  intro ev
  have h : φ (y 0) * ev u = 1 := (map_mul φ _ _).symm.trans
    ((congrArg φ inv).trans (map_one φ))
  have nz : ev u ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  have eq (j : Fin (b+1)) : φ (y j) = ev (principalNum23 u j) / ev u := by
    apply (eq_div_iff nz).mpr
    cases j using Fin.cases with
    | zero =>
      rw [h]
      simp [ev,principalNum23,specializeGraphParameter,chartExpression]
    | succ i =>
      rw [succ]
      simp [ev,principalNum23,specializeGraphParameter,chartExpression]
  refine ⟨nz,?_,eq,fun k => eq (f k)⟩
  rw [← one_div]
  exact (eq_div_iff nz).mpr h
#print axioms principalFraction23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
