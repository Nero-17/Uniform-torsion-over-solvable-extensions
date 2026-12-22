import Q473Plus.Effect.PolarizedPreserve
import Q473Plus.Effect.SymImageTransform
import Q473Plus.Effect.TripleTransform
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r m n p l s b t : ℕ}

theorem polarized_preserve_ideal (ref : HermannBound Ω)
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
    let H := hyperplaneQuery one (fun i => extendParams (Fin b) (A i)) g (2 * level d)
    let Q := polarizedFamily one d power e mark origin P G A g chart
    ∀ (scale : ∀ (u v w : Fin r → Ω) (z : Ω), z ≠ 0 →
      (holds c G (Sum.elim y (triple u v (z • w))) ↔ holds c G (Sum.elim y (triple u v w))))
      (marked : holds c M x → holds c M y)
      (lift : ∀ u : Fin b → Ω, holds c chart (Sum.elim u x) →
        ∃ v : Fin b → Ω, holds c chart (Sum.elim v y) ∧
          Ideal.map (symPull f).toRingHom (equations (familyCoeff c (Sum.elim u x)) g) =
            equations (familyCoeff c (Sum.elim v y)) g ∧
          (holds c H (Sum.elim u x) → holds c H (Sum.elim v y))),
      holds c Q x → holds c Q y := by
  intro P G A M H Q scale marked lift
  apply polarized_preserve c one d power e mark origin a bgraph g chart x y f ha marked
  intro u hu
  obtain ⟨v,hv,eq,hpow⟩ := lift u hu
  refine ⟨v,hv,?_,hpow⟩
  exact (fixedSymmetry_transform ref c one hc Sum.inr (Sum.inr ∘ origin) P G g
    (Sum.elim u x) (Sum.elim v y) f (cone_transform_points c one a x y f ha)
    (cone_transform_graphs c one bgraph x y f hb) scale zero
    (Ideal.map (symPull f).toRingHom) (symPull_ideal_injective f) eq
    (symImage_transform c g _ _ f eq)).mp
end Q473Plus.Effect.Atlas.Query

