import Q473Plus.Lie.RawTree

namespace Q473Plus.Lie.Greenberg.RawOps

variable {C A : Type} [CommRing A] [DecidableEq A]
  {o : RawOps C} {e : C → A} (h : o.Models e)

def checkKills (o : RawOps C) (F G : List C) (q : C)
    (w : List (Expression C)) : Bool :=
  F.all fun a => w.any fun u => o.eqB (o.run G u) (o.mul q a)

include h in
theorem checkKills_spec (F G : List C) (q : C) (w : List (Expression C)) :
    o.checkKills F G q w = true ↔
      ∀ a ∈ inputs e F, ∃ u ∈ w,
        (expr e u).value (inputs e G) = e q * a := by
  simp only [checkKills, List.all_eq_true, List.any_eq_true, h.eqB,
    run_spec o h, h.mul]
  constructor
  · intro H a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact H b hb
  · intro H a ha
    exact H (e a) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))

include h in
theorem checkKills_complete (F G : List C) (q : C)
    (H : ∀ a ∈ inputs e F, ∃ u : Expression A,
      u.value (inputs e G) = e q * a) :
    ∃ w : List (Expression C), o.checkKills F G q w = true := by
  have lift : ∀ a : ↥(inputs e F), ∃ u : Expression C,
      (expr e u).value (inputs e G) = e q * a.val := by
    intro a
    obtain ⟨v, hv⟩ := H a.val a.property
    obtain ⟨u, hu⟩ := expr_onto h.onto v
    exact ⟨u, by rw [hu]; exact hv⟩
  choose f hf using lift
  refine ⟨(inputs e F).attach.toList.map f, (checkKills_spec h F G q _).mpr ?_⟩
  intro a ha
  refine ⟨f ⟨a, ha⟩, List.mem_map.mpr ⟨⟨a, ha⟩, ?_, rfl⟩, hf ⟨a, ha⟩⟩
  simp

end Q473Plus.Lie.Greenberg.RawOps
