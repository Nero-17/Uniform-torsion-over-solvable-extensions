import Q473Plus.Effect.MarkedFamily
namespace Q473Plus.Effect.Atlas.Query

def markedTorsionEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (N : ℕ) (e : A ≃+ B) : torsionPoints N A ≃+ torsionPoints N B where
  toFun x := ⟨e x.val, by
    change N • e x.val = 0
    have hx : N • x.val = 0 := x.property
    rw [← map_nsmul, hx, map_zero]⟩
  invFun x := ⟨e.symm x.val, by
    change N • e.symm x.val = 0
    have hx : N • x.val = 0 := x.property
    rw [← map_nsmul, hx, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

theorem marked_transform {Ω : Type} [Field Ω] {r p m N : ℕ} [NeZero N]
    (T U : Set (Fin r → Ω)) [AddCommGroup T] [AddCommGroup U]
    (e : T ≃+ U) (x y : Fin p → Ω)
    (origin : Fin r → Fin p) (mark : Fin (m+m) → Fin r → Fin p)
    (w : torsionPoints N T →+ torsionPoints N T →+ ZMod N)
    (w' : torsionPoints N U →+ torsionPoints N U →+ ZMod N)
    (pair : ∀ a b, w' (markedTorsionEquiv N e a) (markedTorsionEquiv N e b) = w a b)
    (zeroSlot : ∀ t : T, x ∘ origin = t.val → y ∘ origin = (e t).val)
    (slots : ∀ i (t : T), x ∘ mark i = t.val → y ∘ mark i = (e t).val)
    (hx : x ∘ origin = (0 : T).val ∧
      ∃ f : (Fin (m+m) → ZMod N) ≃+ torsionPoints N T,
        (∀ i, x ∘ mark i = (f (Pi.single i 1)).val.val) ∧
        ∀ i j, w (f (Pi.single i 1)) (f (Pi.single j 1)) = symplecticEntry N i j) :
    y ∘ origin = (0 : U).val ∧
      ∃ f : (Fin (m+m) → ZMod N) ≃+ torsionPoints N U,
        (∀ i, y ∘ mark i = (f (Pi.single i 1)).val.val) ∧
        ∀ i j, w' (f (Pi.single i 1)) (f (Pi.single j 1)) = symplecticEntry N i j := by
  obtain ⟨hz,f,hf,hw⟩ := hx
  refine ⟨by simpa only [map_zero] using zeroSlot 0 hz,
    f.trans (markedTorsionEquiv N e),fun i => slots i _ (hf i),?_⟩
  intro i j
  exact (pair (f (Pi.single i 1)) (f (Pi.single j 1))).trans (hw i j)
end Q473Plus.Effect.Atlas.Query

