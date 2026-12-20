import Q473HilbertOverlapLevel
import HilbertReal24Mark

namespace Q473Plus.Effect.Payload.HilbertGroup
open Q473Plus.Effect.Atlas.Query CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_overlap_torsion_actions {K : Type} [Field K] [CharZero K]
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
          (L : Type) [Field L] [Algebra K L] (n r : ℕ) (x : Fin n → L)
          (D : HilbertMarkInput K x r d N),
          letI := D.ag
          ∀ (H : Type) [AddCommGroup H] (readPoint : (T ⟶ X) → H)
            (left right : torsionPoints N D.S →+ H),
            (∀ k (t : torsionPoints N D.S), x ∘ D.mark k = t.val.val →
              left t = readPoint (u ≫ pullback.fst (V.f i) (V.f j) ≫ (m i k).val)) →
            (∀ k (t : torsionPoints N D.S), x ∘ D.mark k = t.val.val →
              right t = readPoint (u ≫ pullback.snd (V.f i) (V.f j) ≫ (m j k).val)) →
            left = right := by
  obtain ⟨a, ha, eq, glue⟩ :=
    graphTriple24_overlap_level h s p third base e he refs U func tests
  refine ⟨a, ha, eq, ?_⟩
  intro V d N nz m compat
  obtain ⟨M, hm, units, sums, level⟩ := glue V d N m compat
  refine ⟨M, hm, units, sums, ?_⟩
  intro i j T u L _ _ n r x D
  letI := D.ag
  intro H _ readPoint left right hl hr
  obtain ⟨_, E, marks, _, _⟩ := D.full
  have agree : left.comp E.toAddMonoidHom = right.comp E.toAddMonoidHom :=
    level i j T u H readPoint (left.comp E.toAddMonoidHom) (right.comp E.toAddMonoidHom) (fun k => hl k _ (marks k)) (fun k => hr k _ (marks k))
  apply AddMonoidHom.ext
  intro t
  obtain ⟨v, rfl⟩ := E.surjective t
  exact DFunLike.congr_fun agree v

#print axioms graphTriple24_overlap_torsion_actions
end Q473Plus.Effect.Payload.HilbertGroup

