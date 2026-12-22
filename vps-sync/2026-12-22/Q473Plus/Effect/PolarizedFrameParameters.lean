import Q473Plus.Effect.ConeTransform
import Q473Plus.Effect.PolarizedSlots
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r m n p l s b t : ℕ}

theorem polarized_frame_parameters (c : R → k) (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (bgraph : Fin t → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (g : Fin s → Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (divisorChart : Query R (Fin b ⊕ Fin p)) (chart : Query R (Fin p)) :
    let P := coneQuery one a
    let G := coneQuery one bgraph
    let A := fun i => (a i).recode Formula.coeff (fun j => .var j.2)
    let valid := both chart (polarizedFamily one d power e mark origin P G A g divisorChart)
    let slots := Fin.cons origin mark
    ∀ (realize : ∀ x : Fin p → Ω, holds c valid x →
        ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω), ∃ y : Fin p → Ω, holds c chart y ∧
          coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x) ∧
          coneIdeal c bgraph y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c bgraph x) ∧
          ∀ i, ∃ h, y ∘ slots i = normalizeProjective (f (x ∘ slots i)) h)
      (preserve : ∀ x y : Fin p → Ω, holds c valid x → holds c chart y →
        ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω),
          coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x) →
          coneIdeal c bgraph y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c bgraph x) →
          (∀ i, ∃ h, y ∘ slots i = normalizeProjective (f (x ∘ slots i)) h) →
          holds c (polarizedFamily one d power e mark origin P G A g divisorChart) y)
      (sep : ∀ u y : Fin p → Ω, holds c valid u → holds c valid y →
        coneIdeal c a u = coneIdeal c a y → coneIdeal c bgraph u = coneIdeal c bgraph y →
        (∀ i, u ∘ slots i = y ∘ slots i) → u = y),
    ∃ (T : Set (Fin p → Ω)) (base : T → Fin p → Ω)
      (embed : T → ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω),
      (∀ t, holds c valid (base t)) ∧
      (∀ t f z, holds c P (Sum.elim (embed t f) z) ↔
        holds c P (Sum.elim (base t) (Function.uncurry (inFrame f z)))) ∧
      (∀ t f z, holds c G (Sum.elim (embed t f) z) ↔
        holds c G (Sum.elim (base t) (Function.uncurry (inFrame f z)))) ∧
      (∀ t i f, ∃ h, embed t f ∘ slots i = normalizeProjective (f (base t ∘ slots i)) h) ∧
      (∀ t u f g, embed t f = embed u g → t = u) ∧
      (∀ x, holds c valid x ↔ ∃ t f, embed t f = x) := by
  intro P G A valid slots realize preserve sep
  have hn (x : Fin p → Ω) (hx : holds c valid x) (i : Fin (m+m+1)) :
      normalized (x ∘ slots i) := by
    have h := polarized_slots c one d power e mark origin P G A g divisorChart x hx.2
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => simpa only [slots,Fin.cons_succ] using h.2 i
  refine hilbert_valid_frames c one a bgraph slots valid (fun x h i => (hn x h i).choose)
    (fun x h i => (hn x h i).choose_spec) ?_ sep
  intro x hx f
  obtain ⟨y,hy,ha,hb,hm⟩ := realize x hx f
  exact ⟨y,⟨hy,preserve x y hx hy f ha hb hm⟩,cone_transform c one a x y f ha,
    cone_transform c one bgraph x y f hb,fun i => (hm i).choose_spec⟩
end Q473Plus.Effect.Atlas.Query

