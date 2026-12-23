import Q473Plus.Lie.RepeatedFrame
namespace Q473Plus.Lie.Nearby
open Matrix
variable {V F I J T : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]
    [Fintype J] {d : J → ℕ}

theorem full_reduced_frame473 (Z : Submodule V (I → F)) (fg : Z.FG)
    (full : ∀ i, Pi.single i (1 : F) ∈ Z)
    (E : ∀ i, Fin (d i) → Fin (d i) → Module.End F (I → F))
    (z : ∀ i, Fin (d i))
    (mul : ∀ i a b c, E i a b * E i b c = E i a c)
    (off : ∀ i j, i ≠ j → ∀ a b c e, E i a b * E j c e = 0)
    (cross : ∀ i a b c e, b ≠ c → E i a b * E i c e = 0)
    (diag : (∑ i, ∑ a, E i a a) = 1)
    (stable : ∀ i a b x, x ∈ Z → E i a b x ∈ Z)
    (S : Set (Matrix I I F))
    (noRank : ∀ u v : I → F, vecMulVec u v ∈ S → vecMulVec u v = 0)
    (D : ∀ i, Fin (d i) → Matrix I I F)
    (mem : ∀ i a, D i a ∈ S) (nz : ∀ i a, D i a ≠ 0)
    (proj : ∀ i a x, D i a *ᵥ x = E i a a x)
    (X : T → Matrix I I F) (C : ∀ i, T → Matrix (Fin (d i)) (Fin (d i)) F)
    (act : ∀ i b t v, X t *ᵥ (E i b (z i) v) =
      ∑ a, C i t a b • E i a (z i) v) :
    ∃ (m : J → ℕ) (e : (Σ i, Fin (m i) × Fin (d i)) ≃ I) (P Q : Matrix I I F),
      Q * P = 1 ∧ Z = Submodule.span V (Set.range (fun j => fun i => Q i j)) ∧
      (∀ i, 2 ≤ m i) ∧
      ∀ (L : Type) [Field L] (reduce : F → L), reduce 0 = 0 →
        CommonRepeated (fun t => (P * X t * Q).map reduce) ∧
        ∀ i k b t r, reduce ((P * X t * Q) r (e ⟨i,k,b⟩)) =
          ∑ a, if r = e ⟨i,k,a⟩ then reduce (C i t a b) else 0 := by
  obtain ⟨m,B,e,P,Q,hq,hp,sp,cols⟩ := unit_frame Z fg full E z mul off cross diag stable
  have units := fun i a => unit_projector E z mul off cross B e P Q hp cols i a (D i a) (proj i a)
  have hm : ∀ i, 0 < m i := fun i =>
    unit_nonzero e P Q hq i (z i) _ (nz i (z i)) (units i (z i))
  have hm' := multiplicity_ge_two e hm (fun i => Nat.zero_lt_of_lt (z i).isLt)
    ((fun Y => P * Y * Q) '' S) (fun i a => ⟨D i a,mem i a,units i a⟩)
    (conj_no_rank_one P Q hq S noRank)
  refine ⟨m,e,P,Q,hq,sp,hm',?_⟩
  intro L inst reduce hz
  constructor
  · intro r s
    rcases unit_action E z B e P Q hp cols X C act hm' r s with h | ⟨u,v,h⟩
    · left
      intro t
      exact (congrArg reduce (h t)).trans hz
    · right
      refine ⟨u,v,fun t => ?_⟩
      exact ⟨congrArg reduce (h t).1, (congrArg reduce (h t).2.1).trans hz,
        (congrArg reduce (h t).2.2).trans hz⟩
  · have col : ∀ i k b t r, (X t * Q) r (e ⟨i,k,b⟩) =
        ∑ a, C i t a b * Q r (e ⟨i,k,a⟩) := by
      intro i k b t r
      simp only [Matrix.mul_apply,cols]
      simpa only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        using congrFun (act i b t (B i k)) r
    intro i k b t r
    rw [block_entry e P Q hp X C col]
    by_cases h : ∃ a : Fin (d i), r = e ⟨i,k,a⟩
    · obtain ⟨a,rfl⟩ := h
      simp [Matrix.one_apply,e.injective.eq_iff]
    · push_neg at h
      simp [Matrix.one_apply,h,hz]
end Q473Plus.Lie.Nearby
