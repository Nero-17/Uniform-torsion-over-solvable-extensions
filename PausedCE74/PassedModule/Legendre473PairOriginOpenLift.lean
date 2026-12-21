import Legendre473BaseEquiv

noncomputable section
namespace Q473.Legendre473.PairOriginOpenLift
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

abbrev pairSpace := fieldTarget ⨯ fieldTarget

def originPair : fieldSource ℚ ⟶ pairSpace :=
  prod.lift (fieldPoint (K := ℚ) none) (fieldPoint (K := ℚ) none)

theorem origin_section : originPair.left ≫ pairSpace.hom = 𝟙 (Spec (.of ℚ)) := by
  rw [Over.w]
  change Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = _
  have h : CommRingCat.ofHom (algebraMap ℚ ℚ) = 𝟙 (CommRingCat.of ℚ) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  rw [h, Spec.map_id]

variable (V W : pairSpace.left.Opens)

theorem origin_open : IsOpenImmersion (pullback.fst originPair.left V.ι) := by
  infer_instance

theorem origin_unique :
    ∃! a : pullback originPair.left V.ι ⟶ V.toScheme,
      a ≫ V.ι = pullback.fst originPair.left V.ι ≫ originPair.left := by
  refine ⟨pullback.snd originPair.left V.ι, pullback.condition.symm, ?_⟩
  intro a ha
  apply (cancel_mono V.ι).mp
  exact ha.trans pullback.condition

theorem origin_restricted_section :
    pullback.snd originPair.left V.ι ≫ V.ι ≫ pairSpace.hom =
      pullback.fst originPair.left V.ι := by
  rw [← Category.assoc, ← pullback.condition, Category.assoc,
    origin_section]
  exact Category.comp_id (pullback.fst originPair.left V.ι)

theorem origin_overlap {T : Scheme.{0}} (t : T ⟶ (fieldSource ℚ).left)
    (a : T ⟶ V.toScheme) (b : T ⟶ W.toScheme)
    (ha : a ≫ V.ι = t ≫ originPair.left)
    (hb : b ≫ W.ι = t ≫ originPair.left) :
    ∃! c : T ⟶ pullback V.ι W.ι,
      c ≫ pullback.fst V.ι W.ι = a ∧ c ≫ pullback.snd V.ι W.ι = b := by
  refine ⟨pullback.lift a b (ha.trans hb.symm), ?_, ?_⟩
  · exact ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  · rintro c ⟨hc, hd⟩
    apply pullback.hom_ext
    · rw [hc, pullback.lift_fst]
    · rw [hd, pullback.lift_snd]

end Q473.Legendre473.PairOriginOpenLift
