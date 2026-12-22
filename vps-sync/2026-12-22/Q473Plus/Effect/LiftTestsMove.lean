import Q473Plus.Effect.MarkedQueryMove
namespace Q473Plus.Effect.Atlas.Query
open RankTables Matrix
variable {R k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {r m n p l s : ℕ}

set_option maxHeartbeats 4000000 in
theorem liftTests_move (c : R → k) (one : R) (hone : c one = 1)
    (e : Fin m × Fin r × Fin r ≃ Fin n) (mark : Fin m → Fin r → Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (bgraph : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x y : Fin p → Ω) (F : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (ha : coneIdeal c a y = Ideal.map (framePull 1 (frameEquiv F)).toRingHom (coneIdeal c a x))
    (hb : coneIdeal c bgraph y = Ideal.map (framePull 3 (frameEquiv F)).toRingHom (coneIdeal c bgraph x))
    (marksMoved : ∀ i, ∃ h, y ∘ mark i = normalizeProjective (frameEquiv F (x ∘ mark i)) h)
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω), (∀ i, t i ≠ 0) →
      (holds c (coneQuery one bgraph) (Sum.elim x (Function.uncurry (fun i => t i • u i))) ↔
       holds c (coneQuery one bgraph) (Sum.elim x (Function.uncurry u))))
    (u v : Fin n → Ω)
    (entries : ∀ i l t, v (e (i,l,t)) =
      (F.val * Matrix.of (fun l t => u (e (i,l,t))) * (F⁻¹).val) l t)
    (hx : holds c (liftTests one e mark (coneQuery one a) (coneQuery one bgraph)) (Sum.elim u x)) :
    holds c (liftTests one e mark (coneQuery one a) (coneQuery one bgraph)) (Sum.elim v y) := by
  obtain ⟨B,hB,act⟩ := (liftTests_spec c one hone e mark _ _ x u).mp hx
  apply (liftTests_spec c one hone e mark _ _ y v).mpr
  refine ⟨fun i => F * B i * F⁻¹,?_,?_⟩
  · intro i l t
    have eq : Matrix.of (fun l t => u (e (i,l,t))) = (B i).val := Matrix.ext (hB i)
    rw [entries,eq]
    rfl
  let f := frameEquiv F
  have pull (u w z : Fin r → Ω) :
      Function.uncurry (inFrame f (triple (f u) (f w) (f z))) = triple u w z := by
    funext ⟨i,j⟩
    fin_cases i
    · change f.symm (f u) j = u j
      rw [f.symm_apply_apply]
    · change f.symm (f w) j = w j
      rw [f.symm_apply_apply]
    · change f.symm (f z) j = z j
      rw [f.symm_apply_apply]
  intro i z hz
  obtain ⟨w,rfl⟩ := f.surjective z
  have hw : w ≠ 0 := by
    intro h
    exact hz.1 (by rw [h,map_zero])
  have hV : holds c (coneQuery one a) (Sum.elim x (fun j => w j.2)) := by
    have h := (cone_transform c one a x y f ha (fun j => (f w) j.2)).mp hz.2
    change holds c (coneQuery one a) (Sum.elim x (fun j => f.symm (f w) j.2)) at h
    simpa only [f.symm_apply_apply] using h
  obtain ⟨hn,hm⟩ := marksMoved i
  obtain ⟨t,ht,et⟩ := normalizeProjective_smul_witness _ hn
  have mark_eq : y ∘ mark i = f (t • (x ∘ mark i)) := by
    rw [map_smul]
    exact hm.trans et
  have comm : (F * B i * F⁻¹).val *ᵥ f w = f ((B i).val *ᵥ w) := by
    change (F.val * (B i).val * (F⁻¹).val) *ᵥ (F.val *ᵥ w) =
      F.val *ᵥ ((B i).val *ᵥ w)
    rw [Matrix.mulVec_mulVec, mul_assoc, show (F⁻¹).val * F.val = 1 from F.inv_val, mul_one, Matrix.mulVec_mulVec]
  change holds c (coneQuery one bgraph) (Sum.elim y (triple (f w) (y ∘ mark i)
    ((F * B i * F⁻¹).val *ᵥ f w)))
  rw [mark_eq,comm,cone_transform c one bgraph x y f hb,pull]
  let q := ![w,x ∘ mark i,(B i).val *ᵥ w]
  let d := ![(1 : Ω),t,1]
  have nd (j : Fin 3) : d j ≠ 0 := by fin_cases j <;> simp [d,ht]
  have eq : Function.uncurry (fun j => d j • q j) =
      triple w (t • (x ∘ mark i)) ((B i).val *ᵥ w) := by
    funext ⟨j,k⟩
    fin_cases j <;> simp [Function.uncurry,d,q,triple]
  have eq' : Function.uncurry q = triple w (x ∘ mark i) ((B i).val *ᵥ w) := by
    funext ⟨j,k⟩
    fin_cases j <;> simp [Function.uncurry,q,triple]
  have h := scale q d nd
  rw [eq,eq'] at h
  exact h.mpr (act i w ⟨hw,hV⟩)
end Q473Plus.Effect.Atlas.Query

