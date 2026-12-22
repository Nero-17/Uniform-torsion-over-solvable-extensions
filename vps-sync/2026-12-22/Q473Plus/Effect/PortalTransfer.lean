import Q473Plus.Effect.RatioPoint
namespace Q473Plus.Effect
open Atlas
variable {K S J L : Type} [Field K] [Field S] [Algebra K S] [Field L] [Algebra K L]
    {l : ℕ}

theorem extend_ratio (x : Fin l → S) (y : Fin l → L)
    (B : Subalgebra K S) (coord : B = Algebra.adjoin K (Set.range x))
    (u : B) (s : S) (p : Formula K (Fin l)) (e : chartExpression x p = s)
    (R : Subalgebra K S) (v : R →ₐ[K] L)
    (rep : ∀ i, ∃ a : R, a.val = x i ∧ v a = y i)
    (ns : chartExpression y p ≠ 0) (m : ℕ) (w : S)
    (eq : s = w * (u : S)^(m+1)) (wb₀ : w * (u : S)^m ∈ B) (hw : w ∈ openRing B u) :
    ∃ R' : Subalgebra K S, ∃ v' : R' →ₐ[K] L, ∃ h : R ≤ R',
      v'.comp (Subalgebra.inclusion h) = v ∧ ∃ k : openRing B u ≤ R',
        v' (Subalgebra.inclusion k ⟨w,hw⟩) ≠ 0 := by
  have br : B ≤ R := by
    rw [coord]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,_⟩ := rep i
    exact ha ▸ a.property
  obtain ⟨a,ha,hv⟩ := ratio_expression x y R v rep p
  have hu : v (Subalgebra.inclusion br u) ≠ 0 := by
    have wb : w * (u : S)^m ∈ R := br wb₀
    let z : R := ⟨_,wb⟩
    have az : a = z * Subalgebra.inclusion br u := by
      apply Subtype.ext
      rw [ha,e,eq,pow_succ,← mul_assoc]
      rfl
    intro bad
    exact ns (by rw [← hv,az,map_mul,bad,mul_zero])
  let r := Subalgebra.inclusion br u
  let R' := openRing R r
  let h := open_le R r
  obtain ⟨v',hv'⟩ := point_extension R r v hu
  have k : openRing B u ≤ R' := Algebra.adjoin_mono (Set.insert_subset_insert br)
  refine ⟨R',v',h,AlgHom.ext hv',k,?_⟩
  have az : Subalgebra.inclusion h a =
      Subalgebra.inclusion k ⟨w,hw⟩ * Subalgebra.inclusion h r ^ (m+1) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_inclusion]
    exact ha.trans (e.trans eq)
  intro bad
  exact ns (by rw [← hv,← hv',az,map_mul,bad,zero_mul])
end Q473Plus.Effect
