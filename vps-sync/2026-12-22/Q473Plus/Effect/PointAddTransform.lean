import Q473Plus.Effect.PointTransform
import Q473Plus.Effect.GraphTransform
import Q473Plus.Effect.GraphAddEquiv

namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω A B : Type} [Field k] [Field Ω] [Algebra k Ω] [AddGroup A] [AddGroup B]
    {r p s : ℕ}

theorem point_add_transform (c : R → k) (one : R)
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (P Q : (Fin r → Ω) → Prop)
    (src : ∀ u, P u → ∀ a : Ω, a ≠ 0 → P (a • u))
    (tgt : ∀ u, Q u → ∀ a : Ω, a ≠ 0 → Q (a • u))
    (transport : ∀ v, Q v ↔ P (f.symm v))
    (changeFrame : ∀ z, holds c (coneQuery one b) (Sum.elim y z) ↔
      holds c (coneQuery one b) (Sum.elim x (Function.uncurry (inFrame f z))))
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (a : Fin 3 → Ω), (∀ i, a i ≠ 0) →
      (holds c (coneQuery one b) (Sum.elim x (Function.uncurry (fun i => a i • u i))) ↔
       holds c (coneQuery one b) (Sum.elim x (Function.uncurry u))))
    (S : A ≃ {u // normalized u ∧ P u}) (T : B ≃ {v // normalized v ∧ Q v})
    (source : ∀ a d e, holds c (coneQuery one b)
      (Sum.elim x (Function.uncurry ![(S a).val,(S d).val,(S e).val])) ↔ a + d = e)
    (target : ∀ a d e, holds c (coneQuery one b)
      (Sum.elim y (Function.uncurry ![(T a).val,(T d).val,(T e).val])) ↔ a + d = e) :
    ∃ E : A ≃+ B, ∀ a, ∃ h, (T (E a)).val = normalizeProjective (f (S a).val) h := by
  obtain ⟨points,coord,_⟩ := normalized_point_transform P Q f src tgt transport
  let G := fun a d e : {u // normalized u ∧ P u} => holds c (coneQuery one b)
    (Sum.elim x (Function.uncurry ![a.val,d.val,e.val]))
  let H := fun a d e : {v // normalized v ∧ Q v} => holds c (coneQuery one b)
    (Sum.elim y (Function.uncurry ![a.val,d.val,e.val]))
  have intertwine : ∀ a d e, G a d e ↔ H (points a) (points d) (points e) := by
    intro a d e
    let u := ![a.val,d.val,e.val]
    have nz (i : Fin 3) : u i ≠ 0 := by
      fin_cases i
      · obtain ⟨hn, _⟩ := a.property.1; exact hn
      · obtain ⟨hn, _⟩ := d.property.1; exact hn
      · obtain ⟨hn, _⟩ := e.property.1; exact hn
    have eq : (fun i => normalizeProjective (f (u i)) (by simp [nz i])) =
        ![(points a).val,(points d).val,(points e).val] := by
      funext i
      fin_cases i
      · exact (coord a).choose_spec.symm
      · exact (coord d).choose_spec.symm
      · exact (coord e).choose_spec.symm
    have h := normalized_graph_transform c one b x y f changeFrame scale u nz
    rw [eq] at h
    exact h.symm
  refine ⟨graphAddEquiv S T points G H source target intertwine, fun a => ?_⟩
  rw [graphAddEquiv_points]
  exact coord (S a)

end Q473Plus.Effect.Atlas.Query


