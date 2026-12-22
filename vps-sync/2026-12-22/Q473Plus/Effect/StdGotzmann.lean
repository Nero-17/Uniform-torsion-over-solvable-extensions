import Q473Plus.Effect.StdGrassPair
import Q473Plus.Effect.StdSparseDet
import Q473Plus.Effect.StdGrassEntry
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {Ω : Type} [Field Ω] [CharZero Ω]

def nextMonomial (r d : ℕ) (j : Fin r) (b : Fin (chartCount r (d+1)))
    (i : Fin (chartCount r d)) : Bool :=
  decide (∀ a : Fin r, ((chartExpEnum r (d+1) b).val (0,a)).val =
    ((chartExpEnum r d i).val (0,a)).val + if a = j then 1 else 0)

def macMatrix (r d : ℕ) (i : Fin (chartCount r d * r)) (b : Fin (chartCount r (d+1))) :
    GrassTerms (chartCount r d) :=
  grassEntry (finProdFinEquiv.symm i).1 (nextMonomial r d (finProdFinEquiv.symm i).2 b)

def gotzmannPolys (r d : ℕ) (H : ℕ → ℕ) :=
  sparseMinors (chartCount r (d+1) - H (d+1) + 1) (macMatrix r d)

noncomputable def macRows (r d : ℕ) (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω)
    (i : Fin (chartCount r d * r)) (b : Fin 1 × Fin (chartCount r (d+1))) : Ω :=
  let a := (finProdFinEquiv.symm i : Fin (chartCount r d) × Fin r)
  let next := nextMonomial r d a.2 b.2
  (if next a.1 then 1 else 0) - ∑ j, if next j then v (a.1,j) else 0

theorem gotzmannPolys_spec (r d : ℕ) (H : ℕ → ℕ)
    (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω) (h : H (d+1) ≤ chartCount r (d+1)) :
    (∀ i, sparseEval v (gotzmannPolys r d H i) = 0) ↔
    Module.finrank Ω (Submodule.span Ω (Set.range (macRows r d v))) + H (d+1) ≤ chartCount r (d+1) := by
  rw [gotzmannPolys,sparseMinors_spec]
  have e : (fun i => fun j : Fin 1 × Fin (chartCount r (d+1)) =>
      sparseEval v (macMatrix r d i j.2)) = macRows r d v := by
    funext i j
    exact grassEntry_spec _ _ _
  rw [e]
  omega

def GotzmannCriterion (Ω : Type) [Field Ω] (r d q : ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ L : (Fin (chartCount r d) → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d),
    (∀ i, (L (Pi.single i 1)).val = MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      (∏ j : Fin r, (X j : MvPolynomial (Fin r) Ω) ^ ((chartExpEnum r d i).val (0,j)).val)) →
    ∀ v : (Fin (chartCount r d) × Fin (chartCount r d)) → Ω,
    (∃ D : Submodule Ω (Fin (chartCount r d) → Ω),
      chartNormal (firstChartCode (q := q)) D (fun i j => v (i,j))) →
    (Module.finrank Ω (Submodule.span Ω (Set.range (macRows r d v))) + H (d+1) ≤ chartCount r (d+1) ↔
      ∃ U, HilbertLift (Ideal.span (Set.range fun i => (L (Pi.single i 1)).val -
        ∑ j, v (i,j) • (L (Pi.single j 1)).val)) U d H)

theorem gotzmannGrass (r d q : ℕ) (H : ℕ → ℕ)
    (h : H (d+1) ≤ chartCount r (d+1)) (B : GotzmannCriterion Ω r d q H) :
    GrassSpec Ω r d q H (gotzmannPolys r d H) := by
  intro L basis v normal
  exact (gotzmannPolys_spec r d H v h).trans (B L basis v normal)
end Q473Plus.Effect.RankTables.StandardChart

