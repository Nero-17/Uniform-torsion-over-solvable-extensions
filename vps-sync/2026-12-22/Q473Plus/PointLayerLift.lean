import Q473Plus.ProductPoints
import Q473Plus.FourLayerBlocks
open Q473.DepthBridge Q473.PrimeBridge Matrix
namespace Q473Plus
variable {p n g : ℕ} [Fact p.Prime]
  {Γ Δ V W Y : Type} [Group Γ] [Group Δ] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Y]
  [DistribMulAction Γ V] [DistribMulAction Γ W] [DistribMulAction Δ Y]

set_option maxHeartbeats 1200000 in
theorem point_layer_lift (res : Γ →* Δ) (a : LayerCoordinates p (Fin (2*g)) V)
    (b : LayerCoordinates p (Fin (2*g)) W) (c : LayerCoordinates p (FourPairs (Fin (2*g))) Y)
    (e : pairPower V W ≃+ Y) (he : ∀ s : Γ, ∀ v, e (s • v) = (res s) • e v)
    (hn : 0 < n) :
    ∃ u : (FourPairs (Fin (2*g)) → ZMod (p^n)) ≃+ (FourPairs (Fin (2*g)) → ZMod (p^n)),
      ∀ s v, u ((GeneralLinearGroup.map (PadicInt.toZModPow n)
        (fourPairRep (a.representation Γ) (b.representation Γ) s)).val *ᵥ v) =
          (GeneralLinearGroup.map (PadicInt.toZModPow n)
            (c.representation Δ (res s))).val *ᵥ u v := by
  let j := fourLayerJoin (a.coord n hn).symm (b.coord n hn).symm
  have equiv (s : Γ) (v : fourLayerSpace p n g) :
      (j (fourLayerAction (a.representation Γ s) (b.representation Γ s) n v)).val = s • (j v).val := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)))
    · exact inverse_coord_action a hn s v.1.1
    · exact inverse_coord_action b hn s v.1.2
    · exact inverse_coord_action a hn s v.2.1.1
    · exact inverse_coord_action b hn s v.2.1.2
    · exact inverse_coord_action a hn s v.2.2.1.1
    · exact inverse_coord_action b hn s v.2.2.1.2
    · exact inverse_coord_action a hn s v.2.2.2.1
    · exact inverse_coord_action b hn s v.2.2.2.2
  refine ⟨(((fourLayerBlocks p n g).trans j).trans (pointLayerMap e p n)).trans (c.coord n hn),?_⟩
  intro s v
  symm
  apply LayerCoordinates.representation_apply Δ c n hn (res s)
  change (res s) • e (j (fourLayerBlocks p n g v)).val =
    e (j (fourLayerBlocks p n g (((fourPairRep (a.representation Γ) (b.representation Γ) s).val.map
      (PadicInt.toZModPow n)).mulVec v))).val
  rw [fourLayerBlocks_action,equiv,he]

end Q473Plus
