import Mathlib

namespace Q473.Labels2988

variable (K L : Type*) [Field K] [Field L] [Infinite K] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
variable (T : Type*) [Finite T] [MulAction (L ≃ₐ[K] L) T]

theorem label_point (x : T) (f : T → L) :
    ∃ a : L, a ∉ Set.range f ∧ ∀ g : (L ≃ₐ[K] L), g a = a ↔ g • x = x := by
  classical
  let H := MulAction.stabilizer (L ≃ₐ[K] L) x
  let E := IntermediateField.fixedField H
  have hE : E.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
  obtain ⟨b,hb⟩ := Field.exists_primitive_element K E
  have fix (g : (L ≃ₐ[K] L)) : g (E.val b) = E.val b ↔ g • x = x := by
    change _ ↔ g ∈ H
    rw [← hE, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hg
      have he : g.toAlgHom.comp E.val = E.val := by
        have full : Algebra.adjoin K ({b} : Set E) = ⊤ := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic b), hb]
          rfl
        apply AlgHom.ext_of_adjoin_eq_top full
        intro y hy
        have hyb : y = b := hy
        subst y
        exact hg
      intro y hy
      exact DFunLike.congr_fun he (⟨y,hy⟩ : E)
    · intro hg
      exact hg _ b.property
  have hf := (Set.finite_range (fun t => f t - E.val b)).preimage
    (algebraMap K L).injective.injOn
  obtain ⟨c,hc⟩ := hf.exists_notMem
  refine ⟨E.val b + algebraMap K L c, ?_, ?_⟩
  · rintro ⟨t,ht⟩
    apply hc
    refine ⟨t, ?_⟩
    change f t - E.val b = algebraMap K L c
    rw [ht, add_sub_cancel_left]
  · intro g
    rw [map_add, g.commutes, add_left_inj, fix]

theorem labels : ∃ f : T → L, Function.Injective f ∧
    ∀ (g : (L ≃ₐ[K] L)) (t : T), f (g • t) = g (f t) := by
  classical
  have aux (s : Set T) (hs : s.Finite) :
      ∃ f : T → L, (∀ (g : (L ≃ₐ[K] L)) (t : T), f (g • t) = g (f t)) ∧ Set.InjOn f s := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert x s _ _ ih =>
      obtain ⟨f,hf,hi⟩ := ih
      obtain ⟨a,ha,hfix⟩ := label_point K L T x f
      let O := fun t : T => ∃ g : (L ≃ₐ[K] L), g • x = t
      let F := fun t : T => if h : O t then h.choose a else f t
      have orbit (g : (L ≃ₐ[K] L)) : F (g • x) = g a := by
        have h : O (g • x) := ⟨g,rfl⟩
        unfold F
        rw [dite_eq_left h]
        have e := (hfix (g⁻¹ * h.choose)).mpr (by
          rw [mul_smul, h.choose_spec, inv_smul_smul])
        apply g.symm.injective
        change (g⁻¹ * h.choose) a = g.symm (g a)
        rw [e, AlgEquiv.symm_apply_apply]
      have outside (t : T) (h : ¬ O t) : F t = f t := dite_eq_right h
      have equiv (g : (L ≃ₐ[K] L)) (t : T) : F (g • t) = g (F t) := by
        by_cases h : O t
        · obtain ⟨k,rfl⟩ := h
          rw [← mul_smul, orbit, orbit, AlgEquiv.mul_apply]
        · have hn : ¬ O (g • t) := by
            rintro ⟨k,hk⟩
            exact h ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
          rw [outside _ hn, outside _ h, hf]
      have point (t : T) (ht : F t = a) : t = x := by
        by_cases h : O t
        · obtain ⟨g,rfl⟩ := h
          rw [orbit] at ht
          exact (hfix g).mp ht
        · rw [outside _ h] at ht
          exact (ha ⟨t,ht⟩).elim
      have unique (u v : T) (hu : O u) (e : F u = F v) : u = v := by
        obtain ⟨g,rfl⟩ := hu
        rw [orbit] at e
        have hv : g⁻¹ • v = x := point _ (by
          rw [equiv, ← e, ← AlgEquiv.mul_apply, inv_mul_cancel] <;> rfl)
        rw [← hv, smul_inv_smul]
      refine ⟨F,equiv,?_⟩
      intro u hu v hv e
      by_cases h : O u
      · exact unique u v h e
      by_cases k : O v
      · exact (unique v u k e.symm).symm
      rw [outside _ h, outside _ k] at e
      have hx : O x := ⟨1,one_smul _ _⟩
      exact hi ((Set.mem_insert_iff.mp hu).resolve_left (fun eq => h (eq.symm ▸ hx)))
        ((Set.mem_insert_iff.mp hv).resolve_left (fun eq => k (eq.symm ▸ hx))) e
  obtain ⟨f,he,hi⟩ := aux Set.univ (Set.toFinite _)
  exact ⟨f,fun _ _ h => hi (Set.mem_univ _) (Set.mem_univ _) h,he⟩

end Q473.Labels2988
