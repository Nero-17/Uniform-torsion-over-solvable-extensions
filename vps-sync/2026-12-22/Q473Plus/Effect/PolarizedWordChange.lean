import Q473Plus.Effect.PolarizedCoordinateChange
import Q473Plus.Effect.WordDivisor
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r m n p l s b t : ℕ}

set_option maxHeartbeats 4000000 in
theorem polarized_word_change (ref : HermannBound Ω)
    (c : R → k) (one : R) (hc : c one = 1) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (bgraph : Fin t → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (deg : Fin s → ℕ)
    (coeff : (Σ i, Fin (deg i) → Fin r) ≃ Fin b)
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (ha : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x))
    (hb : coneIdeal c bgraph y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c bgraph x))
    (zero : ∃ h, y ∘ origin = normalizeProjective (f (x ∘ origin)) h) :
    let g := wordDivisor (p := p) one deg coeff
    let chart := freeDivisorChart (b := b) (p := p) one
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
      (red : ∀ j, (equations (familyCoeff c y) (normalizedEquations (.inl one) A j)).IsRadical),
      holds c Q x → holds c Q y := by
  intro g chart P G A M Q scale marks hom red
  exact polarized_coordinate_change ref c one hc d power e mark origin a bgraph g chart x y
    f ha hb zero scale marks hom red (word_divisor_lift c one hc deg coeff x y f)
end Q473Plus.Effect.Atlas.Query

