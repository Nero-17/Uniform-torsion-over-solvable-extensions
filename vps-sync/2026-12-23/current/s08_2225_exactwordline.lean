import s08_2215_conditional
import s08_2225_samebasisrho
import s08_2225_derivedextend
import s08_2225_mulvecweight
import s08_2225_matrixcyclicdescent

namespace Q473.ExactWord2225
open LieAlgebra Q473.S082215
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private theorem words_kill
    (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L]
    {J I : Type*} [LieRingModule L (J → K)] [LieModule K L (J → K)]
    (x : Module.Basis I K L) (xs : List L) (hx : ∀ i, x i ∈ xs)
    (N : ℕ) (v : J → K)
    (hw : ∀ z ∈ words (fun a b => ⁅a,b⁆) xs N, ⁅z,v⁆ = 0) :
    ∀ z ∈ derivedSeries K L N, ⁅z,v⁆ = 0 := by
  let B := (ad K L).toLinearMap
  have htop : Submodule.span K {z | z ∈ xs} = ⊤ := by
    apply top_unique
    rw [← x.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact hx i
  have inc (n : ℕ) : (derivedSeries K L n).toSubmodule ≤ derived B ⊤ n := by
    induction n with
    | zero => rw [derived]; exact le_top
    | succ n ih =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span', derived]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact Submodule.subset_span ⟨a,ih ha,b,ih hb,rfl⟩
  have gen := generates B xs N
  rw [htop] at gen
  intro z hz
  have hz' := inc N hz
  clear hz
  rw [gen] at hz'
  induction hz' using Submodule.span_induction with
  | mem y hy => exact hw y hy
  | zero => rw [zero_lie]
  | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_lie, ha, smul_zero]

theorem exactwordline
    (K : Type*) [Field K] [CharZero K] (L : Type*) [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [LieRingModule L (J → K)] [LieModule K L (J → K)]
    (x : Module.Basis I K L) (xs : List L) (hx : ∀ i, x i ∈ xs)
    (N : ℕ) (v : J → K) (hv : v ≠ 0)
    (hw : ∀ z ∈ words (fun a b => ⁅a,b⁆) xs N, ⁅z,v⁆ = 0)
    (A : I → Matrix J J K) (hA : ∀ i, ∀ y : J → K, (A i).mulVec y = ⁅x i, y⁆) :
    let C := LieSubmodule.lieSpan K L ({v} : Set (J → K))
    ∃ (n : ℕ) (b : Module.Basis (Fin n) K C)
      (P : Matrix J (Fin n) K) (Q : Matrix (Fin n) J K)
      (B : I → Matrix (Fin n) (Fin n) K),
      Q * P = 1 ∧ (∀ i, A i * P = P * B i) ∧
      (∀ y : Fin n → K, P.mulVec y = ((∑ d, y d • b d : C) : J → K)) ∧
      ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
        ∃ (u : Fin n → E) (μ : I → E) (w : J → E), u ≠ 0 ∧
          w = (P.map (algebraMap K E)).mulVec u ∧ w ≠ 0 ∧
          (∀ i, ((A i).map (algebraMap K E)).mulVec w = μ i • w) ∧
          ∀ c : I → E, (∑ i, c i • (A i).map (algebraMap K E)).mulVec w =
            (∑ i, c i * μ i) • w := by
  classical
  intro C
  let b := Module.finBasis K C
  have hk := words_kill K L x xs hx N v hw
  obtain ⟨ρ, t, _, _, ht, hvan, ⟨P,Q,B,hvalid⟩, heq⟩ :=
    Q473.SameBasis2225.same_basis_rho K L N v hv hk b x A hA
  have hB := heq P Q B hvalid
  obtain ⟨hn, S, hS, hkill⟩ :=
    Q473.CE74.DerivedExtend2225.derived_extend (E := AlgebraicClosure K)
      ρ N (b.equivFun t) ht hvan
  let M := fun i => (B i).map (algebraMap K (AlgebraicClosure K))
  have hM : ∀ i, M i ∈ S := by
    intro i
    change M i ∈ S.toSubmodule
    rw [hS]
    apply Submodule.subset_span
    exact ⟨x i, by simp only [M, hB]⟩
  obtain ⟨u, μ, hu, eig⟩ :=
    Q473.Cyclic2225.mulvecweight S N _ hn hkill M hM
  obtain ⟨E, fd, u', μ', w, hu', _, _, hw', hw0, _, ev, comb⟩ :=
    Q473.CE74.Descend2225.matrix_cyclic_descent A B P Q hvalid.2.1 hvalid.1 u μ hu eig
  exact ⟨_, b, P, Q, B, hvalid.1, hvalid.2.1, hvalid.2.2,
    E, fd, u', μ', w, hu', hw', hw0, ev, comb⟩

end Q473.ExactWord2225

#print axioms Q473.ExactWord2225.exactwordline
