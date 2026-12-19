import Q473Plus.Effect.NormalizedGraph
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω X Y : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

theorem normalized_fiber (c : R → k) (one : R) (q : Query R (Fin r))
    (g : Query R (Fin 3 × Fin r)) (f : X → Y)
    (b : Y → Fin (r+r) → Ω) (inj : Function.Injective b)
    (a : X → Fin r → Ω) (sep : Function.Injective (fun x => (a x,b (f x))))
    (valid : ∀ y, (normalized (b y ∘ Fin.castAdd r) ∧ holds c q (b y ∘ Fin.castAdd r)) ∧
      (normalized (b y ∘ Fin.natAdd r) ∧ holds c q (b y ∘ Fin.natAdd r)))
    (image : ∀ y u, (normalized u ∧ holds c g (triple (b y ∘ Fin.castAdd r)
      (b y ∘ Fin.natAdd r) u)) ↔ (u,b y) ∈ Set.range (fun x => (a x,b (f x)))) (y : Y) :
    ∃ w : Fin (r+r) → Ω, holds c (pairTarget one q) w ∧
      Nonempty ({x // f x = y} ≃ {u // holds c (graphOutput one g) (Sum.elim u w)}) := by
  refine ⟨b y,(pairTarget_spec c one q _).mpr (valid y),?_⟩
  let φ : {x // f x = y} → {u // holds c (graphOutput one g) (Sum.elim u (b y))} :=
    fun x => ⟨a x.val,(graphOutput_spec c one g _ _).mpr ((image y _).mpr
      ⟨x.val,Prod.ext rfl (congrArg b x.property)⟩)⟩
  refine ⟨Equiv.ofBijective φ ⟨?_,?_⟩⟩
  · intro x z h
    exact Subtype.ext (sep (Prod.ext (congrArg Subtype.val h)
      (congrArg b (x.property.trans z.property.symm))))
  · rintro ⟨u,hu⟩
    obtain ⟨x,hx⟩ := (image y u).mp ((graphOutput_spec c one g _ _).mp hu)
    exact ⟨⟨x,inj (congrArg Prod.snd hx)⟩,Subtype.ext (congrArg Prod.fst hx)⟩
end Q473Plus.Effect.Atlas.Query
