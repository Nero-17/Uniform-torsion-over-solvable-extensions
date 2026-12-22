import Q473Plus.Effect.PointAddTransform
import Q473Plus.Effect.MarkedFamily
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p l s : ℕ}

theorem marked_point_equiv (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (T U : Set (Fin r → Ω)) [AddCommGroup T] [AddCommGroup U]
    (points : ∀ u, u ∈ T ↔ normalized u ∧ holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)))
    (points₂ : ∀ u, u ∈ U ↔ normalized u ∧ holds c (coneQuery one a) (Sum.elim y (fun j => u j.2)))
    (law : ∀ v w : T, ∀ u : Fin r → Ω, normalized u →
      (holds c (coneQuery one b) (Sum.elim x (triple v.val w.val u)) ↔ (v + w).val = u))
    (law₂ : ∀ v w : U, ∀ u : Fin r → Ω, normalized u →
      (holds c (coneQuery one b) (Sum.elim y (triple v.val w.val u)) ↔ (v + w).val = u))
    (ha : ∀ z, holds c (coneQuery one a) (Sum.elim y z) ↔
      holds c (coneQuery one a) (Sum.elim x (Function.uncurry (inFrame f z))))
    (hb : ∀ z, holds c (coneQuery one b) (Sum.elim y z) ↔
      holds c (coneQuery one b) (Sum.elim x (Function.uncurry (inFrame f z))))
    (src : ∀ u : Fin r → Ω, holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)) →
      ∀ t : Ω, t ≠ 0 → holds c (coneQuery one a) (Sum.elim x (fun j => (t • u) j.2)))
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω), (∀ i, t i ≠ 0) →
      (holds c (coneQuery one b) (Sum.elim x (Function.uncurry (fun i => t i • u i))) ↔
       holds c (coneQuery one b) (Sum.elim x (Function.uncurry u)))) :
    ∃ g : T ≃+ U, ∀ v : T, ∃ h, (g v).val = normalizeProjective (f v.val) h := by
  let P := fun u : Fin r → Ω => holds c (coneQuery one a) (Sum.elim x (fun j => u j.2))
  let Q := fun u : Fin r → Ω => holds c (coneQuery one a) (Sum.elim y (fun j => u j.2))
  have transport (v) : Q v ↔ P (f.symm v) := ha (fun j => v j.2)
  have tgt (u) (hu : Q u) (t : Ω) (ht : t ≠ 0) : Q (t • u) := by
    rw [transport, map_smul]
    exact src _ ((transport _).mp hu) t ht
  let S : T ≃ {u // normalized u ∧ P u} :=
    ⟨fun v => ⟨v.val,(points _).mp v.property⟩,
     fun v => ⟨v.val,(points _).mpr v.property⟩,fun _ => rfl,fun _ => rfl⟩
  let D : U ≃ {u // normalized u ∧ Q u} :=
    ⟨fun v => ⟨v.val,(points₂ _).mp v.property⟩,
     fun v => ⟨v.val,(points₂ _).mpr v.property⟩,fun _ => rfl,fun _ => rfl⟩
  have eq (v w u : Fin r → Ω) : Function.uncurry ![v,w,u] = triple v w u := by
    funext ⟨i,j⟩
    fin_cases i <;> simp [Function.uncurry,triple]
  refine point_add_transform c one b x y f P Q src tgt transport hb scale S D ?_ ?_
  · intro v w u
    rw [eq]
    exact (law v w u.val ((points _).mp u.property).1).trans
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro v w u
    rw [eq]
    exact (law₂ v w u.val ((points₂ _).mp u.property).1).trans
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
end Q473Plus.Effect.Atlas.Query

