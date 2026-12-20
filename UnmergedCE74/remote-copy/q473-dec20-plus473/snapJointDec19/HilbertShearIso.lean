import HilbertGroupLaws
import HilbertGraphIso

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {X S T : Scheme.{0}} {h : X ⟶ S}
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)

theorem unique_translate {b : T ⟶ S} (laws : Laws a ha e he b)
    (inverse : ∀ x : Point h b, ∃ y : Point h b, sum a ha x y = unitPoint e he b)
    (x z : Point h b) : ∃! y : Point h b, sum a ha x y = z := by
  obtain ⟨v,hv⟩ := inverse x
  refine ⟨sum a ha v z, ?_, ?_⟩
  · change sum a ha x (sum a ha v z) = z
    rw [← laws.assoc, hv, laws.left]
  · intro y hy
    rw [← hy, ← laws.assoc, laws.comm v x, hv, laws.left]

variable (σ : pullback h h ⟶ pullback h h)
    (first : σ ≫ pullback.fst h h = pullback.fst h h)
    (second : σ ≫ pullback.snd h h = a)

include first second in
theorem shear_unique_lift (t : T ⟶ pullback h h)
    (laws : ∀ b : T ⟶ S, Laws a ha e he b)
    (inverse : ∀ (b : T ⟶ S) (x : Point h b),
      ∃ y : Point h b, sum a ha x y = unitPoint e he b) :
    ∃! u : T ⟶ pullback h h, u ≫ σ = t := by
  let b := (t ≫ pullback.fst h h) ≫ h
  let x : Point h b := ⟨t ≫ pullback.fst h h, rfl⟩
  let z : Point h b := ⟨t ≫ pullback.snd h h, by
    dsimp [b]
    rw [Category.assoc, Category.assoc, pullback.condition]⟩
  obtain ⟨y,hy,uniq⟩ := unique_translate a ha e he (laws b) (inverse b) x z
  let u := pullback.lift x.val y.val (x.property.trans y.property.symm)
  refine ⟨u, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, first]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, second]
      exact congrArg Subtype.val hy
  · intro w hw
    have wx : w ≫ pullback.fst h h = x.val := by
      change _ = t ≫ pullback.fst h h
      rw [← hw, Category.assoc, first]
    have wz : w ≫ a = z.val := by
      change _ = t ≫ pullback.snd h h
      rw [← hw, Category.assoc, second]
    let v : Point h b := ⟨w ≫ pullback.snd h h, by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, wx]⟩
    have eq : pullback.lift x.val v.val (x.property.trans v.property.symm) = w := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, wx]
      · exact pullback.lift_snd _ _ _
    have hv : sum a ha x v = z := by
      apply Subtype.ext
      exact (congrArg (fun k => k ≫ a) eq).trans wz
    have vy := uniq v hv
    apply pullback.hom_ext
    · exact wx.trans (pullback.lift_fst _ _ _).symm
    · exact (congrArg Subtype.val vy).trans (pullback.lift_snd _ _ _).symm

include first second in
theorem hilbert_shear_iso {K : Type} [Field K] [CharZero K]
    (π : pullback h h ⟶ Spec (.of K)) [IsSeparated σ] [QuasiCompact σ]
    [LocallyOfFiniteType σ] [IsIntegral (pullback h h)] [Smooth π]
    (refs : SchemeCitations)
    (laws : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Laws a ha e he b)
    (inverse : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : Point h b), ∃ y : Point h b, sum a ha x y = unitPoint e he b) :
    IsIso σ := by
  apply hilbert_graph_iso σ π refs
  intro L _ _ _ t _
  exact shear_unique_lift a ha e he σ first second t (laws L) (inverse L)

end Q473Plus.Effect.Payload.HilbertGroup
