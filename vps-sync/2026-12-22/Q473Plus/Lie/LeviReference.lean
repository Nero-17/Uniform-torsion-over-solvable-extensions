import Q473Plus.Lie.WordGeneric
namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas Triple LieAlgebra

/-- Levi's theorem in its subalgebra form over an algebraically closed field of characteristic zero. -/
def LeviReference : Prop :=
  ∀ (K V : Type) [Field K] [CharZero K] [IsAlgClosed K] [LieRing V] [LieAlgebra K V]
    [FiniteDimensional K V], ∃ S : LieSubalgebra K V,
      IsSemisimple K S ∧ IsCompl S.toSubmodule (radical K V).toSubmodule

theorem radical_layer {K V : Type} [Field K] [LieRing V] [LieAlgebra K V]
    [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] V)
    (eq : ∀ x y, B x y = ⁅x,y⁆) : ∃ m, layer B (radical K V).toSubmodule m = ⊥ := by
  let R := radical K V
  obtain ⟨m,hm⟩ := IsSolvable.solvable K R
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hm
  have aux (n : ℕ) : layer B R.toSubmodule n ≤ (derivedSeriesOfIdeal K V n R).toSubmodule := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [layer,derivedSeriesOfIdeal_succ]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      rw [eq]
      exact LieSubmodule.lie_mem_lie (ih hx) (ih hy)
  refine ⟨m,eq_bot_iff.mpr ?_⟩
  have h := aux m
  rw [hm] at h
  exact h

theorem levi_component (levi : LeviReference) {r : ℕ}
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (jac : ∀ x y z, Jac B x y z) (sk : ∀ x y, B x y = -B y x) :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
      (_ : IsKilling K L) (i : L →ₗ[K] (Fin r → K)) (R : Submodule K (Fin r → K)) (m : ℕ),
      (∀ x y : L, i ⁅x,y⁆ = B (i x) (i y)) ∧ LinearMap.range i ⊔ R = ⊤ ∧
      layer B R m = ⊥ := by
  let : LieRing (Fin r → K) := {
    bracket := fun x y => B x y
    add_lie := by intros; simp [map_add]
    lie_add := by intros; simp [map_add]
    lie_self := by
      intro x
      have h : (2 : K) • B x x = 0 := by rw [two_smul,← sub_neg_eq_add,← sk x x,sub_self]
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    leibniz_lie := jac }
  let : LieAlgebra K (Fin r → K) := { lie_smul := fun t x y => map_smul (B x) t y }
  obtain ⟨S,hs,compl⟩ := levi K (Fin r → K)
  obtain ⟨m,hm⟩ := radical_layer B (fun _ _ => rfl)
  refine ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,S.toSubmodule.subtype,
    (radical K (Fin r → K)).toSubmodule,m,fun _ _ => rfl,?_,hm⟩
  rw [Submodule.range_subtype]
  exact compl.sup_eq_top
end Q473Plus.Lie.Grid.Model
