import Q473Plus.Effect.TensorLattice
import Q473Plus.Effect.DvrIntersection
import Q473Plus.Effect.DifferentialDenominator
import Q473Plus.Effect.AlternatedIntegral
import Q473Plus.Effect.BlockDual

namespace Q473Plus.Effect.Degree
variable {k K I J : Type} [Field k] [Field K] [Algebra k K] [Fintype I]
    {n m : I → ℕ}

noncomputable def blockBasis (n m : I → ℕ) (b : Module.Basis J K (KaehlerDifferential k K)) :
    Module.Basis (∀ i, Fin (m i) → Fin (n i) → J) K (differentialBlocks k K n m) :=
  Basis.piTensorProduct (fun i => Basis.piTensorProduct (fun _ : Fin (m i) =>
    Basis.piTensorProduct (fun _ : Fin (n i) => b)))

theorem word_coord_integral (A : Subring K) (b : Module.Basis J K (KaehlerDifferential k K))
    (reg : ∀ j x, x ∈ A → b.coord j (KaehlerDifferential.D k K x) ∈ A)
    (a : I → A) (u : ∀ i, Fin (n i) → A) (p : ∀ i, Fin (m i) → Fin (n i) → J) :
    (blockBasis n m b).coord p (productWord k m (fun i j => (u i j : K)) (fun i => (a i : K))) ∈ A := by
  unfold blockBasis productWord
  rw [blockDual_coord, blockDual_apply]
  apply A.prod_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  apply A.mul_mem (a i).property
  unfold tensorWord
  rw [blockDual_coord, blockDual_apply]
  apply A.prod_mem
  intro l _
  rw [blockDual_coord]
  exact alternated_integral A (fun j => b.coord (p i l j)) (fun j => (u i j : K))
    (fun t j => reg _ _ (u i t).property)

theorem lattice_integral (A : Subring K) (b : Module.Basis J K (KaehlerDifferential k K))
    (reg : ∀ j x, x ∈ A → b.coord j (KaehlerDifferential.D k K x) ∈ A)
    (w : differentialBlocks k K n m) (hw : w ∈ wordLattice k n m A)
    (p : ∀ i, Fin (m i) → Fin (n i) → J) : (blockBasis n m b).coord p w ∈ A := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,u,rfl⟩ := hy
    exact word_coord_integral A b reg a u p
  | zero => rw [map_zero]; exact A.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
  | smul a y _ ih =>
    change (blockBasis n m b).coord p ((a : K) • y) ∈ A
    rw [map_smul, smul_eq_mul]
    exact A.mul_mem a.property ih

theorem tensor_descent (A : Subring K) [IsNoetherianRing A] [IsIntegrallyClosed A] [IsFractionRing A K]
    (base : ∀ t : k, algebraMap k K t ∈ A) (b : Module.Basis J K (KaehlerDifferential k K))
    (reg : ∀ j x, x ∈ A → b.coord j (KaehlerDifferential.D k K x) ∈ A)
    (w : differentialBlocks k K n m)
    (hw : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ t : k, algebraMap k K t ∈ O) → A ≤ O.toSubring → w ∈ wordLattice k n m O.toSubring)
    (p : ∀ i, Fin (m i) → Fin (n i) → J) : (blockBasis n m b).coord p w ∈ A := by
  apply dvr_intersection A
  intro O hO ha clear
  exact lattice_integral O.toSubring b (fun j => differential_denominator A O ha clear
    (b.coord j) (reg j)) w (hw O hO (fun t => ha (base t)) ha) p

end Q473Plus.Effect.Degree

