import Mathlib

namespace Q473.CE74.Tensor288
open scoped TensorProduct
noncomputable section

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {T : Type*} [AddCommGroup T] [Module R T]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev lattice (R T : Type*) [CommRing R] [Algebra R S] [AddCommGroup T] [Module R T] :=
  LinearMap.range (TensorProduct.mk R S T 1)

abbrev integers (R : Type*) [CommRing R] [Algebra R S] :=
  LinearMap.range (Algebra.linearMap R S)

def action (g : T ≃ₗ[R] T) :
    ((S ⊗[R] T) ⧸ lattice S R T) →ₗ[R] ((S ⊗[R] T) ⧸ lattice S R T) :=
  (lattice S R T).mapQ (lattice S R T)
    ((g.toLinearMap.baseChange S).restrictScalars R) (by
      rintro _ ⟨t, rfl⟩
      exact ⟨g t, rfl⟩)

theorem coordinates (b : Module.Basis ι R T) (g : T ≃ₗ[R] T) :
    ∃ E : ((S ⊗[R] T) ⧸ lattice S R T) ≃ₗ[R] (ι → S ⧸ integers S R),
      (∀ x i, E ((lattice S R T).mkQ x) i =
        (integers S R).mkQ ((b.baseChange S).repr x i)) ∧
      ∀ y i, E (action S g y) i =
        ∑ j, LinearMap.toMatrix b b g.toLinearMap i j • E y j := by
  let B := b.baseChange S
  let q := (integers S R).mkQ
  let F : (S ⊗[R] T) →ₗ[R] (ι → S ⧸ integers S R) :=
    LinearMap.pi fun i => q.comp ((B.coord i).restrictScalars R)
  have coord (x : S ⊗[R] T) (i : ι) : F x i = q (B.repr x i) := rfl
  have basisCoord (t : T) (i : ι) :
      B.repr (1 ⊗ₜ[R] t) i = algebraMap R S (b.repr t i) := by
    simp [B, Algebra.smul_def]
  have surj : Function.Surjective F := by
    intro y
    choose z hz using fun i => (integers S R).mkQ_surjective (y i)
    obtain ⟨x, hx⟩ := B.equivFun.surjective z
    rw [Module.Basis.equivFun_apply] at hx
    refine ⟨x, funext fun i => ?_⟩
    rw [coord, hx]
    exact hz i
  have hk : lattice S R T = LinearMap.ker F := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      change q (B.repr (1 ⊗ₜ[R] t) i) = 0
      rw [basisCoord]
      exact (Submodule.Quotient.mk_eq_zero (integers S R)).mpr ⟨b.repr t i, rfl⟩
    · intro x hx
      have h (i : ι) : ∃ a : R, algebraMap R S a = B.repr x i := by
        have hi : q (B.repr x i) = 0 := congrFun (LinearMap.mem_ker.mp hx) i
        exact (Submodule.Quotient.mk_eq_zero (integers S R)).mp hi
      choose a ha using h
      obtain ⟨t, ht⟩ := b.equivFun.surjective a
      rw [Module.Basis.equivFun_apply] at ht
      refine ⟨t, B.equivFun.injective ?_⟩
      funext i
      change B.repr (1 ⊗ₜ[R] t) i = B.repr x i
      rw [basisCoord, ht]
      exact ha i
  let E := (Submodule.quotEquivOfEq _ _ hk).trans (F.quotKerEquivOfSurjective surj)
  refine ⟨E, fun _ _ => rfl, ?_⟩
  intro y i
  obtain ⟨x, rfl⟩ := (lattice S R T).mkQ_surjective y
  let G := g.toLinearMap.baseChange S
  change q (B.repr (G x) i) = ∑ j, LinearMap.toMatrix b b g.toLinearMap i j • q (B.repr x j)
  have mat (j : ι) : LinearMap.toMatrix B B G i j =
      algebraMap R S (LinearMap.toMatrix b b g.toLinearMap i j) := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change B.repr (G (B j)) i = _
    simpa only [B, G, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul] using
      basisCoord (g.toLinearMap (b j)) i
  have row := congrFun (LinearMap.toMatrix_mulVec_repr B B G x) i
  change (∑ j, LinearMap.toMatrix B B G i j * B.repr x j) = B.repr (G x) i at row
  rw [← row, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mat, ← Algebra.smul_def, map_smul]

theorem padic_coordinates {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (b : Module.Basis ι ℤ_[p] M) (g : M ≃ₗ[ℤ_[p]] M) :
    ∃ E : ((ℚ_[p] ⊗[ℤ_[p]] M) ⧸ lattice ℚ_[p] ℤ_[p] M) ≃ₗ[ℤ_[p]]
        (ι → ℚ_[p] ⧸ integers ℚ_[p] ℤ_[p]),
      (∀ x i, E ((lattice ℚ_[p] ℤ_[p] M).mkQ x) i =
        (integers ℚ_[p] ℤ_[p]).mkQ ((b.baseChange ℚ_[p]).repr x i)) ∧
      ∀ y i, E (action ℚ_[p] g y) i =
        ∑ j, LinearMap.toMatrix b b g.toLinearMap i j • E y j :=
  coordinates ℚ_[p] b g

end
end Q473.CE74.Tensor288
