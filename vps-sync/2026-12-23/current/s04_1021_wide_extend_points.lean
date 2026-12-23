import CommonLayerCheck
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι]
  (eqs neq : α → List (EquationCode (β ⊕ ι)))
  (F : ℕ → Type) [∀ n, Field (F n)]
  (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
  (layer : α → ℕ)

def widePoint (a : α) (u : β → F (layer a)) (x : ι → F (layer a)) : Prop :=
  satisfies ((eqs a).map (decodeEquation (layerCoeff F c f N (layer a))))
    ((neq a).map (decodeEquation (layerCoeff F c f N (layer a)))) (Sum.elim u x)

theorem wideExtendPoints [Encodable β] [Encodable ι] (a b : α) (t : ℕ)
    (h : layerCheck eqs neq N layer a (.extend b) t = true) :
    ∃ g : F (layer a) →+* F (layer b), ∀ u : β → F (layer a),
      (∀ x, widePoint eqs neq F c f N layer a u x ↔
        widePoint eqs neq F c f N layer b (g ∘ u) (g ∘ x)) ∧
      ∃ j : {x // widePoint eqs neq F c f N layer a u x} ↪
          {y // widePoint eqs neq F c f N layer b (g ∘ u) y},
        ∀ x, (j x).val = g ∘ x.val := by
  change checkFibreExtend eqs neq (fitsLayer eqs neq N layer) a b t = true at h
  obtain ⟨yes, codes⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨he, hn⟩ := of_decide_eq_true codes
  obtain ⟨g, compat⟩ := fitsLayerSound eqs neq F c f N layer a b t yes
  refine ⟨g, ?_⟩
  intro u
  have iffPoint (x : ι → F (layer a)) :
      widePoint eqs neq F c f N layer a u x ↔
        widePoint eqs neq F c f N layer b (g ∘ u) (g ∘ x) := by
    have e : Sum.elim (g ∘ u) (g ∘ x) = coords g (Sum.elim u x) := by
      funext i
      cases i <;> rfl
    unfold widePoint
    rw [compat.1, compat.2, he, hn, e]
    refine ⟨preserve g _ _ _, ?_⟩
    intro hy
    constructor
    · intro p hp
      have v := hy.1 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      rw [scalarEval] at v
      exact g.injective (v.trans (map_zero g).symm)
    · intro p hp hz
      have v := hy.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      rw [scalarEval, hz, map_zero] at v
      exact v rfl
  refine ⟨iffPoint, ⟨fun x => ⟨g ∘ x.val, (iffPoint x.val).mp x.property⟩, ?_⟩, fun _ => rfl⟩
  intro x y hxy
  apply Subtype.ext
  funext i
  exact g.injective (congrFun (congrArg Subtype.val hxy) i)

#print axioms wideExtendPoints
end Q473Plus.Effect.FiniteProof.Extend19
