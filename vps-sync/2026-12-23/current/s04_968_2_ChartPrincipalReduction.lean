import s04_968_2_BiFractionCharts

namespace Q473.BiFractionCharts968
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
  (A B : Subalgebra k E)

private theorem clearPower (a : A) (ha : (a : E) ≠ 0) (b : E)
    (h : b ∈ A ⊔ Algebra.adjoin k ({(a : E)⁻¹} : Set E)) :
    ∃ n : ℕ, (a : E)^n * b ∈ A := by
  have h' : b ∈ Algebra.adjoin k ((A : Set E) ∪ {(a : E)⁻¹}) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact h
  clear h
  induction h' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using (show x ∈ A from hx)⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨1, by simpa only [pow_one, mul_inv_cancel₀ ha] using A.one_mem⟩
  | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_add]
    apply A.add_mem
    · rw [mul_comm ((a : E)^m) ((a : E)^n), mul_assoc]
      exact A.mul_mem (A.pow_mem a.property n) hm
    · rw [mul_assoc]
      exact A.mul_mem (A.pow_mem a.property m) hn
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact A.mul_mem hm hn

theorem chartPrincipalReduction (a : A) (ha : a ≠ 0) (b : E) (hb : b ≠ 0)
    (h : b ∈ A ⊔ Algebra.adjoin k ({(a : E)⁻¹} : Set E)) :
    ∃ (n : ℕ) (c : A), (c : E) = (a : E)^n * b ∧ c ≠ 0 ∧
      (A ⊔ Algebra.adjoin k ({(a : E)⁻¹} : Set E)) ⊔ Algebra.adjoin k {b⁻¹} =
      A ⊔ Algebra.adjoin k ({((a*c : A) : E)⁻¹} : Set E) := by
  have ha' : (a : E) ≠ 0 := fun e => ha (Subtype.ext e)
  obtain ⟨n, hn⟩ := clearPower A a ha' b h
  let c : A := ⟨(a : E)^n * b, hn⟩
  have hc : (c : E) ≠ 0 := mul_ne_zero (pow_ne_zero n ha') hb
  refine ⟨n, c, rfl, fun e => hc (congrArg Subtype.val e), ?_⟩
  let U := (A ⊔ Algebra.adjoin k ({(a : E)⁻¹} : Set E)) ⊔ Algebra.adjoin k {b⁻¹}
  let V := A ⊔ Algebra.adjoin k ({((a*c : A) : E)⁻¹} : Set E)
  have hAV : A ≤ V := le_sup_left
  have hd : ((a : E) * (c : E))⁻¹ ∈ V := by
    have hi : Algebra.adjoin k ({((a*c : A) : E)⁻¹} : Set E) ≤ V := le_sup_right
    exact hi (Algebra.subset_adjoin (Set.mem_singleton _))
  have hiA : (a : E)⁻¹ ∈ V := by
    have e : (a : E)⁻¹ = (c : E) * ((a : E) * (c : E))⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [e]
    exact V.mul_mem (hAV c.property) hd
  have hiB : b⁻¹ ∈ V := by
    have e : b⁻¹ = ((a : E) * (a : E)^n) * ((a : E) * (c : E))⁻¹ := by
      change b⁻¹ = ((a : E) * (a : E)^n) * ((a : E) * ((a : E)^n * b))⁻¹
      rw [← mul_assoc (a : E) ((a : E)^n) b, mul_inv_rev, mul_left_comm,
        mul_inv_cancel₀ (mul_ne_zero ha' (pow_ne_zero n ha')), mul_one]
    rw [e]
    exact V.mul_mem (hAV (A.mul_mem a.property (A.pow_mem a.property n))) hd
  have hX : Algebra.adjoin k ({(a : E)⁻¹} : Set E) ≤ U :=
    le_sup_right.trans le_sup_left
  have hY : Algebra.adjoin k ({b⁻¹} : Set E) ≤ U := le_sup_right
  have hx : (a : E)⁻¹ ∈ U := hX (Algebra.subset_adjoin (Set.mem_singleton _))
  have hy : b⁻¹ ∈ U := hY (Algebra.subset_adjoin (Set.mem_singleton _))
  refine le_antisymm (sup_le (sup_le hAV (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hiA)))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hiB))) ?_
  refine sup_le (le_sup_left.trans le_sup_left) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_))
  change ((a : E) * ((a : E)^n * b))⁻¹ ∈ U
  rw [mul_inv_rev, mul_inv_rev, ← inv_pow]
  exact U.mul_mem (U.mul_mem hy (U.pow_mem hx n)) hx

theorem commonPrincipal (a : A) (b : B) (ha : a ≠ 0) (hb : b ≠ 0)
    (hB : B ≤ A ⊔ Algebra.adjoin k ({(a : E)⁻¹} : Set E))
    (hA : A ≤ B ⊔ Algebra.adjoin k ({(b : E)⁻¹} : Set E))
    (he : (A ⊔ Algebra.adjoin k ({(a : E)⁻¹} : Set E)) ⊔ Algebra.adjoin k {(b : E)⁻¹} =
      (B ⊔ Algebra.adjoin k ({(b : E)⁻¹} : Set E)) ⊔ Algebra.adjoin k {(a : E)⁻¹}) :
    ∃ (d : A) (e : B), d ≠ 0 ∧ e ≠ 0 ∧
      A ⊔ Algebra.adjoin k ({(d : E)⁻¹} : Set E) =
      B ⊔ Algebra.adjoin k ({(e : E)⁻¹} : Set E) := by
  obtain ⟨_, c, _, hc, h₁⟩ := chartPrincipalReduction A a ha (b : E)
    (fun h => hb (Subtype.ext h)) (hB b.property)
  obtain ⟨_, f, _, hf, h₂⟩ := chartPrincipalReduction B b hb (a : E)
    (fun h => ha (Subtype.ext h)) (hA a.property)
  exact ⟨a*c, b*f, mul_ne_zero ha hc, mul_ne_zero hb hf, h₁.symm.trans (he.trans h₂)⟩

#print axioms chartPrincipalReduction
#print axioms commonPrincipal
end Q473.BiFractionCharts968
