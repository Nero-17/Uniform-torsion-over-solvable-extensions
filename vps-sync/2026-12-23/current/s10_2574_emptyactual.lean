import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Filter Module
namespace Q473.CE74.Empty2574
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E : Scheme.{u}} (G : E.Modules)

theorem stalks_zero
    (empty : {x : E | ¬ Subsingleton (G.presheaf.stalk x)} = ∅) :
    IsZero G := by
  have zero (x : E) : Subsingleton (G.presheaf.stalk x) := by
    by_contra h
    have hx : x ∈ {y : E | ¬ Subsingleton (G.presheaf.stalk y)} := h
    rw [empty] at hx
    exact hx
  apply (IsZero.iff_id_eq_zero G).mpr
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  ext s
  change s = (0 : Γ(G, U))
  let F : TopCat.Sheaf Ab E := ⟨G.presheaf, G.isSheaf⟩
  apply TopCat.Presheaf.section_ext F U s 0
  intro x hx
  exact (zero x).elim _ _

theorem twist_sections (z : IsZero G) (T : E.Modules ⥤ E.Modules)
    [T.Additive] (U : E.Opens) : Subsingleton Γ(T.obj G, U) := by
  have idz : 𝟙 (T.obj G) = 0 := by
    rw [← T.map_id, (IsZero.iff_id_eq_zero G).mp z, T.map_zero]
  have allzero (s : Γ(T.obj G, U)) : s = 0 := by
    exact congrArg (fun f : T.obj G ⟶ T.obj G => f.app U s) idz
  exact ⟨fun x y => (allzero x).trans (allzero y).symm⟩

theorem empty_HP {K : Type*} [Field K]
    (T : ℕ → E.Modules ⥤ E.Modules) [∀ m, (T m).Additive]
    [∀ m, Module K Γ((T m).obj G, ⊤)]
    (P : Polynomial ℚ)
    (sections : ∀ᶠ m : ℕ in atTop,
      P.eval (m : ℚ) = (finrank K Γ((T m).obj G, ⊤) : ℚ))
    (empty : {x : E | ¬ Subsingleton (G.presheaf.stalk x)} = ∅) :
    P = 0 := by
  have z := stalks_zero G empty
  obtain ⟨N, hN⟩ := eventually_atTop.1 sections
  apply Polynomial.eq_zero_of_infinite_isRoot
  have inf : (Set.range (fun n : ℕ => ((N + n : ℕ) : ℚ))).Infinite := by
    apply Set.infinite_range_of_injective
    intro i j eq
    exact Nat.add_left_cancel (Nat.cast_injective (R := ℚ) eq)
  apply inf.mono
  rintro _ ⟨n, rfl⟩
  letI := twist_sections G z (T (N+n)) ⊤
  change P.eval ((N + n : ℕ) : ℚ) = 0
  rw [hN _ (Nat.le_add_right N n), finrank_zero_of_subsingleton, Nat.cast_zero]

end
end Q473.CE74.Empty2574
