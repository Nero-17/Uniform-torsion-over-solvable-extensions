import Q473Plus.AllImages
open Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus
noncomputable section
variable {p n : ℕ}
def joinKilled (V W : Type) [AddCommGroup V] [AddCommGroup W] (p n : ℕ) :
    (killedBy V p n × killedBy W p n) ≃+ killedBy (V × W) p n where
  toFun z := ⟨(z.1.val,z.2.val), Prod.ext z.1.property z.2.property⟩
  invFun z := (⟨z.val.1,congrArg Prod.fst (show (p^n) • z.val = 0 from z.property)⟩,
    ⟨z.val.2,congrArg Prod.snd (show (p^n) • z.val = 0 from z.property)⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def pointLayerMap {V W : Type} [AddCommGroup V] [AddCommGroup W] (e : V ≃+ W) (p n : ℕ) :
    killedBy V p n ≃+ killedBy W p n where
  toFun z := ⟨e z.val,by
    change (p^n) • e z.val = 0
    rw [← map_nsmul,show (p^n) • z.val = 0 from z.property,map_zero]⟩
  invFun z := ⟨e.symm z.val,by
    change (p^n) • e.symm z.val = 0
    rw [← map_nsmul,show (p^n) • z.val = 0 from z.property,map_zero]⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv z := Subtype.ext (e.apply_symm_apply z.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

abbrev pairPower (V W : Type) := (V × W) × ((V × W) × ((V × W) × (V × W)))

def fourLayerJoin {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    (e : U ≃+ killedBy V p n) (f : U ≃+ killedBy W p n) :
    pairPower U U ≃+ killedBy (pairPower V W) p n :=
  let a := (e.prodCongr f).trans (joinKilled V W p n)
  let b := (a.prodCongr a).trans (joinKilled _ _ p n)
  let c := (a.prodCongr b).trans (joinKilled _ _ p n)
  (a.prodCongr c).trans (joinKilled _ _ p n)

theorem inverse_coord_action {Γ V I : Type} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]
    [Fintype I] [DecidableEq I] [Fact p.Prime] (E : LayerCoordinates p I V) (hn : 0 < n)
    (s : Γ) (v : I → ZMod (p^n)) :
    ((E.coord n hn).symm (((E.representation Γ s).val.map (PadicInt.toZModPow n)).mulVec v)).val =
      s • ((E.coord n hn).symm v).val := by
  let x := (E.coord n hn).symm v
  let y : killedBy V p n := ⟨s • x.val,by
    change (p^n) • (s • x.val) = 0
    rw [← smul_comm s (p^n),show (p^n) • x.val = 0 from x.property,smul_zero]⟩
  have h := LayerCoordinates.representation_apply Γ E n hn s x y rfl
  rw [show E.coord n hn x = v from (E.coord n hn).apply_symm_apply v] at h
  rw [h,AddEquiv.symm_apply_apply]
end
end Q473Plus
