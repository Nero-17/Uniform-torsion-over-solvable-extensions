import Q473Plus.Effect.ConeScale
import Q473Plus.Effect.GraphScaleBlocks
import Q473Plus.Effect.LiftTestsMove
import Q473Plus.Effect.PairingQueryMove
import Q473Plus.Effect.PolarizedGeometric
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r m n p l s b t : ℕ}

set_option maxHeartbeats 4000000 in
theorem polarized_coordinate_change (ref : HermannBound Ω)
    (c : R → k) (one : R) (hc : c one = 1) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (bgraph : Fin t → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (g : Fin s → Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (chart : Query R (Fin b ⊕ Fin p))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (ha : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x))
    (hb : coneIdeal c bgraph y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c bgraph x))
    (zero : ∃ h, y ∘ origin = normalizeProjective (f (x ∘ origin)) h) :
    let P := coneQuery one a
    let G := coneQuery one bgraph
    let A := fun i => (a i).recode Formula.coeff (fun j => .var j.2)
    let M := markedFamily one d power e mark origin P G
    let Q := polarizedFamily one d power e mark origin P G A g chart
    ∀ (scale : ∀ (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω), (∀ i, t i ≠ 0) →
      (holds c G (Sum.elim x (Function.uncurry (fun i => t i • u i))) ↔
       holds c G (Sum.elim x (Function.uncurry u))))
      (marks : ∀ i, ∃ h, y ∘ mark i = normalizeProjective (f (x ∘ mark i)) h)
      (hom : ∀ i, ∃ n, ((A i).poly (familyCoeff c x)).IsHomogeneous n)
      (red : ∀ j, (equations (familyCoeff c y) (normalizedEquations (.inl one) A j)).IsRadical)
      (lift : ∀ u : Fin b → Ω, holds c chart (Sum.elim u x) →
         (∀ i, ∃ n, ((g i).poly (familyCoeff c (Sum.elim u x))).IsHomogeneous n) ∧
         ∃ v : Fin b → Ω, holds c chart (Sum.elim v y) ∧
           Ideal.map (symPull f).toRingHom (equations (familyCoeff c (Sum.elim u x)) g) =
             equations (familyCoeff c (Sum.elim v y)) g),
      holds c Q x → holds c Q y := by
  intro P G A M Q scale marks hom red lift
  obtain ⟨F,rfl⟩ := frameEquiv.surjective f
  have third := (graph_scale_blocks c one bgraph x y (frameEquiv F) hb scale).2
  refine polarized_geometric ref c one hc d power e mark origin a bgraph g chart x y
    (frameEquiv F) ha hb zero third ?_ hom red lift
  refine marked_query_move c one power e mark a bgraph x d origin y (frameEquiv F) ha hb
    zero marks (cone_scale c one a x hom) scale ?_
  exact pairing_query_move c one _ e _ x y F
    (liftTests_move c one hc e mark a bgraph x y F ha hb marks scale)
end Q473Plus.Effect.Atlas.Query

