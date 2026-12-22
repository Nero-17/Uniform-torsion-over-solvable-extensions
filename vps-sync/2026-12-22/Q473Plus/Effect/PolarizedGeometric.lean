import Q473Plus.Effect.PolarizedPreserveIdeal
import Q473Plus.Effect.ConeRadicalSingle
import Q473Plus.Effect.HyperplaneFrameChange
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r m n p l s b t : ℕ}

theorem polarized_geometric (ref : HermannBound Ω)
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
    ∀ (scale : ∀ (u v w : Fin r → Ω) (z : Ω), z ≠ 0 →
      (holds c G (Sum.elim y (triple u v (z • w))) ↔ holds c G (Sum.elim y (triple u v w))))
      (marked : holds c M x → holds c M y)
      (hom : ∀ i, ∃ n, ((A i).poly (familyCoeff c x)).IsHomogeneous n)
      (red : ∀ j, (equations (familyCoeff c y) (normalizedEquations (.inl one) A j)).IsRadical)
      (lift : ∀ u : Fin b → Ω, holds c chart (Sum.elim u x) →
         (∀ i, ∃ n, ((g i).poly (familyCoeff c (Sum.elim u x))).IsHomogeneous n) ∧
         ∃ v : Fin b → Ω, holds c chart (Sum.elim v y) ∧
           Ideal.map (symPull f).toRingHom (equations (familyCoeff c (Sum.elim u x)) g) =
             equations (familyCoeff c (Sum.elim v y)) g),
      holds c Q x → holds c Q y := by
  intro P G A M Q scale marked hom red lift
  apply polarized_preserve_ideal ref c one hc d power e mark origin a bgraph g chart x y f ha hb zero scale marked
  intro u hu
  obtain ⟨hg,v,hv,hD⟩ := lift u hu
  refine ⟨v,hv,hD,?_⟩
  intro pass
  let B := fun i => extendParams (Fin b) (A i)
  have hX : Ideal.map (symPull f).toRingHom (equations (familyCoeff c (Sum.elim u x)) B) ≤
      (equations (familyCoeff c (Sum.elim v y)) B).radical := by
    simp only [equations,B,extendParams_poly]
    exact cone_radical_single c one a x y f ha
  have he (j : Fin r) :
      equations (familyCoeff c (Sum.elim v y)) (normalizedEquations (.inl one) B j) =
      equations (familyCoeff c y) (normalizedEquations (.inl one) A j) := by
    unfold equations
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [normalizedEquations, Fin.cons_succ, B, extendParams_poly]
  refine hyperplane_frame_change ref c one hc B g (2 * level d) _ _ f ?_ hg hX
    (fun j => (he j).symm ▸ red j) hD pass
  intro i
  simpa only [B, extendParams_poly] using hom i
end Q473Plus.Effect.Atlas.Query

