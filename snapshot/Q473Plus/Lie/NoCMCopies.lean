import Q473Plus.Lie.GeometricTrace

namespace Q473Plus.Effect.Swap
open Q473.Rank Q473.ModelBridge

theorem copies_of_no_rankone {N J K I : Type} [Fintype N] [DecidableEq N]
    [Fintype J] [DecidableEq J] [Field K] [CharZero K] [Fintype I]
    (A : I → Matrix N N ℤ)
    (exclude : ∀ y : I → K, ¬hasRankOne (linComb A y))
    (P : Matrix J N K) (Q : Matrix N J K)
    (h1 : Q * P = 1) (h2 : P * Q = 1) (C : Coordinates J)
    (copies : ∀ u : C.units,
      (Finset.univ.filter fun x => C.block x = u.val.1 ∧ C.row x = u.val.2.2).card =
        C.mult u.val.1)
    (U : Matrix I C.units K) (V : Matrix C.units I K)
    (hUV : V * U = 1)
    (he : ∀ t, P * (Int.castRingHom K).mapMatrix (A t) =
      (∑ u, U t u • standard C u) * P) (x : J) :
    2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ Fintype.card N := by
  classical
  let u : C.units := ⟨(C.block x,C.row x,C.row x), C.complete x x rfl⟩
  let S := Finset.univ.filter fun z => C.block z = C.block x ∧ C.row z = C.row x
  have card : S.card = C.mult (C.block x) := copies u
  rw [← card]
  constructor
  · by_contra! hs
    have mx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩
    have uniq (z : J) (hz : C.block z = C.block x ∧ C.row z = C.row x) : z = x :=
      Finset.card_le_one.mp (show S.card ≤ 1 by omega)
        z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩) x mx
    have eq (i j : J) : (standard C u : Matrix J J K) i j =
        (if i = x then 1 else 0) * (if j = x then 1 else 0) := by
      by_cases hj : j = x
      · subst j
        simp [standard,unitEntry,u,C.recover]
      · have hz : ¬ (C.block j = C.block x ∧ C.row j = C.row x) := fun h => hj (uniq j h)
        simp only [standard,Matrix.of_apply,unitEntry,u]
        rw [ite_eq_right (fun h => hz ⟨h.1,h.2.1⟩), ite_eq_right hj,mul_zero]
    have hr : hasRankOne (standard C u : Matrix J J K) := by
      refine ⟨⟨x,x,by rw [eq]; simp⟩,?_⟩
      intro i j k l
      rw [eq,eq,eq,eq]
      ac_rfl
    apply exclude (V u)
    apply (hasRankOne_changeBasis_iff P Q h1 h2 _).mp
    have hl : linComb A (V u) = ∑ t, V u t • (Int.castRingHom K).mapMatrix (A t) := by
      ext i j
      simp only [linComb_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      rfl
    rw [hl,Matrix.mul_sum]
    have push (t : I) : P * (V u t • (Int.castRingHom K).mapMatrix (A t)) =
        (V u t • (∑ j, U t j • ((standard C j) : Matrix J J K))) * P := by
      rw [Matrix.mul_smul,he]
      exact (Matrix.smul_mul (V u t) (∑ j, U t j • (standard C j : Matrix J J K)) P).symm
    have factor (f : I → Matrix J J K) : (∑ t, f t * P) = (∑ t, f t) * P := by
      ext a b
      simp only [Matrix.sum_apply,Matrix.mul_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
    simp only [push]
    rw [factor (fun t => V u t • (∑ j, U t j • (standard C j : Matrix J J K))), Matrix.mul_assoc,h2, Matrix.mul_one,expand_coordinates U (standard C) (V u)]
    have hv (j : C.units) : (∑ t, V u t * U t j) = (1 : Matrix C.units C.units K) u j :=
      congrArg (fun Z : Matrix C.units C.units K => Z u j) hUV
    simp only [hv,Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    exact hr
  · have rank := (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
    rw [h2, Matrix.rank_one] at rank
    exact (Finset.card_le_univ _).trans rank

end Q473Plus.Effect.Swap

namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit Q473.Variety
open Q473.DepthBridge Q473.PrimeBridge Q473.GroupTheory Q473Plus.Lie.Primes

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)

inductive SplitActionOrder (D : ℕ) : Prop where
  | mk (J K : Type) [Fintype J] [DecidableEq J] [Field K] [CharZero K]
    (M : Matrix (Fin (Module.finrank ℤ (MemberOrder i))) (Fin (Module.finrank ℤ (MemberOrder i))) ℤ)
    (hg : ∀ s t, M s t = (basisMatrices ρ b i s * basisMatrices ρ b i t).trace)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D)
    (P : Matrix J (Fin (2*g)) K) (Q : Matrix (Fin (2*g)) J K)
    (h1 : Q * P = 1) (h2 : P * Q = 1) (C : Coordinates J)
    (closed : ∀ t ∈ C.units, flipIndex t ∈ C.units)
    (rowExists : ∀ t : C.units, ∃ y, C.block y = t.val.1 ∧ C.row y = t.val.2.1)
    (copies : ∀ u : C.units,
      (Finset.univ.filter fun x => C.block x = u.val.1 ∧ C.row x = u.val.2.2).card =
        C.mult u.val.1)
    (U : Matrix (Fin (Module.finrank ℤ (MemberOrder i))) C.units K)
    (V : Matrix C.units (Fin (Module.finrank ℤ (MemberOrder i))) K)
    (hUV : V * U = 1)
    (he : ∀ t, P * (Int.castRingHom K).mapMatrix (basisMatrices ρ b i t) =
      (∑ u, U t u • standard C u) * P)

theorem SplitActionOrder.member_split {D : ℕ}
    (geom : PoincareData i.variety (fun a : MemberOrder i => matrixAction (ρ i) (b i) a))
    (w : SplitActionOrder ρ b i D) : MemberSplitOrder ρ b i D := by
  cases w with
  | mk J K M hg hM hd P Q h1 h2 C closed rowExists copies U V hUV he =>
    refine MemberSplitOrder.mk J K M hg hM hd P Q h1 h2 C closed rowExists copies U V hUV he ?_
    have reg : RegularGenerators (basisMatrices ρ b i) :=
      (geom.split.regular i.nonCM).reindex (Module.finBasis ℤ (MemberOrder i))
    have exclude := no_rankOne_of_split_model (basisMatrices ρ b i)
      (fun L _ _ _ y => reg.hasRepeatedBlocks L y) K
    intro x
    simpa only [Fintype.card_fin] using
      copies_of_no_rankone (basisMatrices ρ b i) exclude P Q h1 h2 C copies U V hUV he x

end Q473Plus.Effect.Swap
