import Q473Plus.Effect.MarkedFamilyGroup
import Q473Plus.Effect.MarkedFrameSlots
import Q473Plus.Effect.TargetGroup
import Q473Plus.Effect.ConeTransportGeometry
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {r m n p l s : ℕ}

set_option maxHeartbeats 4000000 in
theorem marked_query_move (c : R → k) (one : R) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (bgraph : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x : Fin p → Ω) (d : ℕ)
    (origin : Fin r → Fin p)
    (y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (ha : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x))
    (hb : coneIdeal c bgraph y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c bgraph x))
    (zeroMoved : ∃ h, y ∘ origin = normalizeProjective (f (x ∘ origin)) h)
    (marksMoved : ∀ i, ∃ h, y ∘ mark i = normalizeProjective (f (x ∘ mark i)) h)
    (src : ∀ u : Fin r → Ω, holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)) →
      ∀ t : Ω, t ≠ 0 → holds c (coneQuery one a) (Sum.elim x (fun j => (t • u) j.2)))
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω), (∀ i, t i ≠ 0) →
      (holds c (coneQuery one bgraph) (Sum.elim x (Function.uncurry (fun i => t i • u i))) ↔
       holds c (coneQuery one bgraph) (Sum.elim x (Function.uncurry u))))
    (pair : holds c (pairingQuery one (fun i j => power (symplecticEntry (level d) i j).val)
      e (liftTests one e mark (coneQuery one a) (coneQuery one bgraph))) x →
      holds c (pairingQuery one (fun i j => power (symplecticEntry (level d) i j).val)
      e (liftTests one e mark (coneQuery one a) (coneQuery one bgraph))) y)
    (hx : holds c (markedFamily one d power e mark origin (coneQuery one a) (coneQuery one bgraph)) x) :
    holds c (markedFamily one d power e mark origin (coneQuery one a) (coneQuery one bgraph)) y := by
  classical
  let V := coneQuery one a
  let G := coneQuery one bgraph
  let T : Set (Fin r → Ω) := {u | normalized u ∧ holds c V (Sum.elim x (fun j => u j.2))}
  let U : Set (Fin r → Ω) := {u | normalized u ∧ holds c V (Sum.elim y (fun j => u j.2))}
  obtain ⟨A,law,hz,b,hm⟩ := markedFamily_group one d power e mark origin V G c x T
    (fun _ => Iff.rfl) hx
  letI : AddCommGroup T := A
  obtain ⟨inst,g,coord,law₂⟩ := target_group c one a bgraph x y f T (fun _ => Iff.rfl) law
    (cone_transform c one a _ _ _ ha) (cone_transform c one bgraph _ _ _ hb) src scale
  letI : AddCommGroup U := inst
  let P := rename (Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r)) V
  have hp (u) : u ∈ U ↔ normalized u ∧ holds c P (Sum.elim y u) := by
    unfold P
    rw [holds_rename]
    have eq : Sum.elim y u ∘ Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r) =
        Sum.elim y (fun j => u j.2) := by funext j; cases j <;> rfl
    rw [eq] <;> exact Iff.rfl
  have hq (u) : u ∈ U ↔ normalized u ∧ holds (familyCoeff c y) (specialize P) u :=
    (hp u).trans (and_congr Iff.rfl (specialize_spec P c y u).symm)
  have hg (v w t : U) : holds (familyCoeff c y) (specialize G) (triple v.val w.val t.val) ↔
      v + w = t := (specialize_spec G c y _).trans
        ((law₂ v w t.val t.property.1).trans Subtype.val_inj)
  rw [markedFamily,holds,familyLevel,holds,realize_spec,Function.comp_id]
  rw [markedFamily,holds,familyLevel,holds] at hx
  refine ⟨(familyAddition_spec one P G c y U hp).mpr ⟨inst,law₂⟩,?_,pair hx.2.2⟩
  apply (markedTorsion_spec _ _ _ _ _ _ _ U hq hg _).mpr
  refine ⟨?_,fun i => g (b i).val,fun i => ⟨?_,?_⟩⟩
  · simpa only [map_zero] using frame_slot_transport T U g f coord x y origin zeroMoved 0 hz
  · exact frame_slot_transport T U g f coord x y (mark i) (marksMoved i) _ (hm i)
  · have ht : level d • (b i).val = 0 := (b i).property
    rw [← map_nsmul,ht,map_zero]
end Q473Plus.Effect.Atlas.Query

