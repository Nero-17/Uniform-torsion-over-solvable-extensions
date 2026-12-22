import Q473Plus.Effect.PointAddTransform
import Q473Plus.Effect.MarkedFamily
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p l s : ℕ}

theorem target_group (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (T : Set (Fin r → Ω)) [AddCommGroup T]
    (points : ∀ u, u ∈ T ↔ normalized u ∧ holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)))
    (law : ∀ v w : T, ∀ u : Fin r → Ω, normalized u →
      (holds c (coneQuery one b) (Sum.elim x (triple v.val w.val u)) ↔ (v + w).val = u))
    (ha : ∀ z, holds c (coneQuery one a) (Sum.elim y z) ↔
      holds c (coneQuery one a) (Sum.elim x (Function.uncurry (inFrame f z))))
    (hb : ∀ z, holds c (coneQuery one b) (Sum.elim y z) ↔
      holds c (coneQuery one b) (Sum.elim x (Function.uncurry (inFrame f z))))
    (src : ∀ u : Fin r → Ω, holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)) →
      ∀ t : Ω, t ≠ 0 → holds c (coneQuery one a) (Sum.elim x (fun j => (t • u) j.2)))
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω), (∀ i, t i ≠ 0) →
      (holds c (coneQuery one b) (Sum.elim x (Function.uncurry (fun i => t i • u i))) ↔
       holds c (coneQuery one b) (Sum.elim x (Function.uncurry u)))) :
    let U : Set (Fin r → Ω) := {u | normalized u ∧ holds c (coneQuery one a) (Sum.elim y (fun j => u j.2))}
    ∃ _inst : AddCommGroup U, ∃ g : T ≃+ U,
      (∀ v : T, ∃ h, (g v).val = normalizeProjective (f v.val) h) ∧
      ∀ v w : U, ∀ u : Fin r → Ω, normalized u →
        (holds c (coneQuery one b) (Sum.elim y (triple v.val w.val u)) ↔ (v + w).val = u) := by
  intro U
  let P := fun u : Fin r → Ω => holds c (coneQuery one a) (Sum.elim x (fun j => u j.2))
  let Q := fun u : Fin r → Ω => holds c (coneQuery one a) (Sum.elim y (fun j => u j.2))
  have transport (v) : Q v ↔ P (f.symm v) := ha (fun j => v j.2)
  have tgt (u) (hu : Q u) (t : Ω) (ht : t ≠ 0) : Q (t • u) := by
    rw [transport, map_smul]
    exact src _ ((transport _).mp hu) t ht
  let S : T ≃ {u // normalized u ∧ P u} :=
    ⟨fun v => ⟨v.val,(points _).mp v.property⟩,
     fun v => ⟨v.val,(points _).mpr v.property⟩,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨pts,hpts,_⟩ := normalized_point_transform P Q f src tgt transport
  let E : T ≃ U := S.trans pts
  letI : AddCommGroup U := E.symm.addCommGroup
  let g : T ≃+ U := { E with
    map_add' := by
      intro v w
      change E (v + w) = E (E.symm (E v) + E.symm (E w))
      rw [E.symm_apply_apply,E.symm_apply_apply] }
  have coord (v : T) : ∃ h, (g v).val = normalizeProjective (f v.val) h := hpts (S v)
  refine ⟨inferInstance,g,coord,?_⟩
  intro v w u hu
  obtain ⟨v,rfl⟩ := g.surjective v
  obtain ⟨w,rfl⟩ := g.surjective w
  obtain ⟨F,hF,_⟩ := normalized_point_transform (fun _ => True) (fun _ => True) f
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => Iff.rfl)
  obtain ⟨z,hz⟩ := F.surjective ⟨u,hu,trivial⟩
  have zcoord : ∃ h, u = normalizeProjective (f z.val) h := by
    obtain ⟨h,he⟩ := hF z
    exact ⟨h,(congrArg Subtype.val hz).symm.trans he⟩
  have eq (v w u : Fin r → Ω) : Function.uncurry ![v,w,u] = triple v w u := by
    funext ⟨i,j⟩
    fin_cases i <;> simp [Function.uncurry,triple]
  let t := ![v.val,w.val,z.val]
  have nz (i : Fin 3) : t i ≠ 0 := by
    fin_cases i
    · obtain ⟨hn,_⟩ := ((points _).mp v.property).1; exact hn
    · obtain ⟨hn,_⟩ := ((points _).mp w.property).1; exact hn
    · obtain ⟨hn,_⟩ := z.property.1; exact hn
  have he : (fun i => normalizeProjective (f (t i)) (by simp [nz i])) =
      ![(g v).val,(g w).val,u] := by
    funext i
    fin_cases i
    · exact (coord v).choose_spec.symm
    · exact (coord w).choose_spec.symm
    · exact zcoord.choose_spec.symm
  have h := normalized_graph_transform c one b x y f hb scale t nz
  rw [he,eq] at h
  unfold t at h
  rw [eq,law v w z.val z.property.1] at h
  rw [h,← map_add]
  let s : {x : Fin r → Ω // normalized x ∧ True} :=
    ⟨(v+w).val,((points _).mp (v+w).property).1,trivial⟩
  have hs : (F s).val = (g (v+w)).val :=
    (hF s).choose_spec.trans (coord (v+w)).choose_spec.symm
  have hz' : (F z).val = u := congrArg Subtype.val hz
  constructor
  · intro e
    have es : s = z := Subtype.ext e
    rw [← hs,es,hz']
  · intro e
    have es : s = z := F.injective (Subtype.ext (hs.trans (e.trans hz'.symm)))
    exact congrArg Subtype.val es
end Q473Plus.Effect.Atlas.Query

