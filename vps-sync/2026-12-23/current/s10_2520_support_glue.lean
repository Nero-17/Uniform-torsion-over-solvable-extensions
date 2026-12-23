import Mathlib
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.Glue2520
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] {d : ℕ}

structure Coordinates (M : X.Modules) (scalar : ∀ U : X.Opens, Γ(X, U) → K)
    (d : ℕ) where
  read : ∀ U : X.Opens, Γ(M, U) →+ (Fin d → K)
  inj : ∀ U, Function.Injective (read U)
  empty : ∀ x, read ⊥ x = 0
  scale : ∀ U (r : Γ(X, U)) x, read U (r • x) = scalar U r • read U x
  res : ∀ {U V : X.Opens} (i : U ⟶ V), U ≠ ⊥ → ∀ x,
    read U (M.presheaf.map i.op x) = read V x

variable {scalar : ∀ U : X.Opens, Γ(X, U) → K}

theorem lift_inclusion {M N : X.Modules} (a : Coordinates M scalar d)
    (b : Coordinates N scalar d)
    (inc : ∀ U : X.Opens, U ≠ ⊥ → Set.range (a.read U) ⊆ Set.range (b.read U)) :
    ∃ f : M ⟶ N, Mono f ∧ ∀ U x, b.read U (f.app U x) = a.read U x := by
  have ex : ∀ U : X.Opens, ∀ x : Γ(M, U), ∃ y, b.read U y = a.read U x := by
    intro U x
    by_cases h : U = ⊥
    · subst U
      exact ⟨0, by rw [b.empty, a.empty]⟩
    exact inc U h ⟨x, rfl⟩
  choose F hF using ex
  let lin (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    { toFun := F U
      map_add' := by
        intro x y
        apply b.inj U
        rw [hF, map_add, map_add, hF, hF]
      map_smul' := by
        intro r x
        change F U (r • x) = r • F U x
        apply b.inj U
        rw [hF, a.scale, b.scale, hF] }
  have nat : ∀ {U V : X.Opens} (i : U ⟶ V) (x : Γ(M, V)),
      F U (M.presheaf.map i.op x) = N.presheaf.map i.op (F V x) := by
    intro U V i x
    apply b.inj U
    by_cases h : U = ⊥
    · subst U
      rw [b.empty, b.empty]
    rw [hF, a.res i h, b.res i h, hF]
  let f : M ⟶ N := ⟨⟨fun U => ModuleCat.ofHom (lin U.unop), by
    intro U V i
    ext x
    exact nat i.unop x⟩⟩
  have hf : ∀ U x, b.read U (f.app U x) = a.read U x := hF
  refine ⟨f, ⟨?_⟩, hf⟩
  intro Z g h e
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  ext x
  apply a.inj U
  rw [← hf, ← hf U (h.app U x)]
  exact congrArg (fun k : Z ⟶ N => b.read U (k.app U x)) e

theorem common_twist {P F Q : X.Modules}
    (lower : Coordinates P scalar d) (generic : Coordinates F scalar d)
    (upper : Coordinates Q scalar d)
    (lo : ∀ U : X.Opens, U ≠ ⊥ →
      Set.range (lower.read U) ⊆ Set.range (generic.read U))
    (hi : ∀ U : X.Opens, U ≠ ⊥ →
      Set.range (generic.read U) ⊆ Set.range (upper.read U)) :
    ∃ (f : P ⟶ F) (g : F ⟶ Q), Mono f ∧ Mono g ∧
      (∀ U x, generic.read U (f.app U x) = lower.read U x) ∧
      (∀ U y, upper.read U (g.app U y) = generic.read U y) := by
  obtain ⟨f, mf, hf⟩ := lift_inclusion lower generic lo
  obtain ⟨g, mg, hg⟩ := lift_inclusion generic upper hi
  exact ⟨f, g, mf, mg, hf, hg⟩
end
end Q473.CE74.Glue2520
