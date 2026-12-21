import Q473HilbertGlueMarkedSums
import HilbertLevelBasis

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_overlap_level {K : Type} [Field K] [CharZero K]
    {G X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [Smooth h] [IsProper h] [IsProper (p ≫ pullback.fst h h ≫ h)]
    [Smooth s] [IsSeparated s] [QuasiCompact s]
    [Smooth (p ≫ pullback.fst h h ≫ h ≫ s)] [Smooth (pullback.fst h h ≫ h ≫ s)]
    (refs : SchemeCitations) (U : (pullback h h).OpenCover.{0})
    [∀ i, IrreducibleSpace (U.X i)]
    [Mono (pullback.lift p third base.symm)]
    (func : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      ∀ x y : Point h b, ∃! z : Point h b, graphTriple24 p third x y z)
    (tests : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      (∀ x : Point h b, graphTriple24 p third (unitPoint e he b) x x) ∧
      (∀ x y z : Point h b, graphTriple24 p third x y z → graphTriple24 p third y x z) ∧
      (∀ x y z u v w : Point h b, graphTriple24 p third x y u →
        graphTriple24 p third y z v → graphTriple24 p third u z w → graphTriple24 p third x v w) ∧
      (∀ x : Point h b, ∃ y : Point h b, graphTriple24 p third x y (unitPoint e he b))) :
    ∃ a : pullback h h ⟶ X, ∃ ha : a ≫ h = pullback.fst h h ≫ h,
      p ≫ a = third ∧
      ∀ (V : S.OpenCover.{0}) (d N : ℕ) [NeZero N]
        (m : ∀ i, Fin (d+d) → Point h (V.f i)),
      (∀ i j k, pullback.fst (V.f i) (V.f j) ≫ (m i k).val =
        pullback.snd (V.f i) (V.f j) ≫ (m j k).val) →
      ∃ M : Fin (d+d) → Point h (𝟙 S),
        (∀ i k, V.f i ≫ (M k).val = (m i k).val) ∧
        (∀ i k, graphTriple24 p third (unitPoint e he (V.f i)) (m i k) (m i k)) ∧
        (∀ i j k l, pullback.fst (V.f i) (V.f j) ≫ (sum a ha (m i k) (m i l)).val =
          pullback.snd (V.f i) (V.f j) ≫ (sum a ha (m j k) (m j l)).val) ∧
        ∀ i j (T : Scheme.{0}) (u : T ⟶ pullback (V.f i) (V.f j))
          (H : Type) [AddCommGroup H] (readPoint : (T ⟶ X) → H)
          (left right : (Fin (d+d) → ZMod N) →+ H),
          (∀ k, left (Pi.single k 1) =
            readPoint (u ≫ pullback.fst (V.f i) (V.f j) ≫ (m i k).val)) →
          (∀ k, right (Pi.single k 1) =
            readPoint (u ≫ pullback.snd (V.f i) (V.f j) ≫ (m j k).val)) →
          left = right := by
  obtain ⟨a, ha, eq, glue⟩ :=
    graphTriple24_glue_marked_sums h s p third base e he refs U func tests
  refine ⟨a, ha, eq, ?_⟩
  intro V d N _ m compat
  obtain ⟨M, hm, units, sums⟩ := glue V (d+d) m compat
  refine ⟨M, hm, units, ?_, ?_⟩
  · intro i j k l
    rw [← sums i k l, ← sums j k l, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  · intro i j T u H _ readPoint left right hl hr
    have basis (k : Fin (d+d)) : left (Pi.single k 1) = right (Pi.single k 1) := by
      rw [hl, hr, compat i j k]
    apply AddMonoidHom.ext
    intro x
    have decomp : (∑ k, (x k).val • (Pi.single k 1 : Fin (d+d) → ZMod N)) = x := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Pi.smul_apply, nsmul_eq_mul]
      · intro i _ h
        simp [Pi.smul_apply, Pi.single_apply, Ne.symm h, h]
      · simp
    exact (congrArg left decomp.symm).trans (by
      rw [← congrArg right decomp]
      simp only [map_sum, map_nsmul, basis])

#print axioms graphTriple24_overlap_level
end Q473Plus.Effect.Payload.HilbertGroup
