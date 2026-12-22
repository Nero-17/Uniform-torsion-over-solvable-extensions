import Q473Plus.Effect.TorsionBasis
import Q473Plus.Effect.PairedBasis
namespace Q473Plus.Effect.Atlas.Query
variable {H : Type} [AddCommGroup H] {N m : ℕ} [NeZero N]

theorem marked_basis (b : Fin m → torsionPoints N H)
    (w : torsionPoints N H →+ torsionPoints N H →+ ZMod N)
    (dual : ∀ i, ∃ y, ∀ j, w (b j) y = if j = i then 1 else 0)
    (card : Nat.card (torsionPoints N H) = N ^ m) :
    ∃ e : (Fin m → ZMod N) ≃+ torsionPoints N H, ∀ i, e (Pi.single i 1) = b i := by
  have kill (x : torsionPoints N H) : N • x = 0 := by
    apply Subtype.ext
    exact x.property
  let v : torsionPoints N H ≃ {x : torsionPoints N H // N • x = 0} :=
    ⟨fun x => ⟨x,kill x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have h := Payload.paired_basis (NeZero.pos N) b w (fun i => kill (b i)) dual
    ((Nat.card_congr v).symm.trans card)
  obtain ⟨e,he⟩ := (torsionBasis_iff N b (fun i => kill (b i))).mp h
  let f : torsionPoints N (torsionPoints N H) ≃+ torsionPoints N H :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,kill x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨e.trans f,he⟩
end Q473Plus.Effect.Atlas.Query
