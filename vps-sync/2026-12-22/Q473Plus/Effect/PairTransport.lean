import Q473Plus.Effect.MarkedFrameSlots
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {A B Ω : Type} [AddCommGroup A] [AddCommGroup B] {N r m p : ℕ}
    [Field Ω]

def transportPairing (e : A ≃+ B) (w : A →+ A →+ ZMod N) : B →+ B →+ ZMod N where
  toFun a := (w (e.symm a)).comp e.symm.toAddMonoidHom
  map_zero' := by ext b; simp
  map_add' := by intro a b; ext d; simp

theorem transportPairing_apply (e : A ≃+ B) (w : A →+ A →+ ZMod N) (a b : A) :
    transportPairing e w (e a) (e b) = w a b := by
  simp [transportPairing]

theorem moved_basis_unique (T U : Set (Fin r → Ω)) [AddCommGroup T] [AddCommGroup U]
    (e : T ≃+ U) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (coord : ∀ t : T, ∃ h, (e t).val = normalizeProjective (f t.val) h)
    (x y : Fin p → Ω) (mark : Fin m → Fin r → Fin p)
    (moved : ∀ i, ∃ h, y ∘ mark i = normalizeProjective (f (x ∘ mark i)) h)
    (a : Fin m → torsionPoints N T) (b : Fin m → torsionPoints N U)
    (ha : ∀ i, x ∘ mark i = (a i).val.val)
    (hb : ∀ i, y ∘ mark i = (b i).val.val) :
    b = fun i => markedTorsionEquiv N e (a i) := by
  funext i
  apply Subtype.ext
  apply Subtype.ext
  exact (hb i).symm.trans (frame_slot_transport T U e f coord x y (mark i) (moved i) _ (ha i))
end Q473Plus.Effect.Atlas.Query

