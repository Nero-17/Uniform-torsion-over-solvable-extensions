import Q473Plus.Effect.SpanConeTransform
import Q473Plus.Effect.PolarizedFrameParameters
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r m n p l s b t : ℕ}
theorem polarized_preserve (c : R → k) (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (bgraph : Fin t → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (g : Fin s → Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (chart : Query R (Fin b ⊕ Fin p))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (ha : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x)) :
    let P := coneQuery one a
    let G := coneQuery one bgraph
    let A := fun i => (a i).recode Formula.coeff (fun j => .var j.2)
    let M := markedFamily one d power e mark origin P G
    let S := fixedSymmetry one Sum.inr (Sum.inr ∘ origin) P G g
    let H := hyperplaneQuery one (fun i => extendParams (Fin b) (A i)) g (2 * level d)
    let Q := polarizedFamily one d power e mark origin P G A g chart
    ∀ (marked : holds c M x → holds c M y)
      (lift : ∀ u : Fin b → Ω, holds c chart (Sum.elim u x) →
        ∃ v : Fin b → Ω, holds c chart (Sum.elim v y) ∧
          (holds c S (Sum.elim u x) → holds c S (Sum.elim v y)) ∧
          (holds c H (Sum.elim u x) → holds c H (Sum.elim v y))),
      holds c Q x → holds c Q y := by
  intro P G A M S H Q marked lift pass
  have spec := polarizedFamily_spec (Ω := Ω) c one d power e mark origin P G A g chart
  obtain ⟨hm,hs,u,hu,hsym,hpow⟩ := (spec x).mp pass
  obtain ⟨v,hv,sy,pow⟩ := lift u hu
  exact (spec y).mpr ⟨marked hm,(spanTest_cone_transform c one a x y f ha).mp hs,
    v,hv,sy hsym,pow hpow⟩
end Q473Plus.Effect.Atlas.Query

