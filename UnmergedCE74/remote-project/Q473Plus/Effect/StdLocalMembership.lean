import Mathlib

namespace Q473Plus.Effect.Atlas.Query
variable {R : Type*} [CommRing R]

theorem std_local_membership (I p : Ideal R) [p.IsMaximal] (f : R) :
    (∃ s, s ∉ p ∧ s * f ∈ I) ↔ f ∈ I ⊔ p * Ideal.span {f} := by
  constructor
  · rintro ⟨s,hs,hf⟩
    letI := Ideal.Quotient.field p
    have nz : Ideal.Quotient.mk p s ≠ 0 :=
      fun h => hs ((Ideal.Quotient.eq_zero_iff_mem).mp h)
    have surj : Function.Surjective (Ideal.Quotient.mk p) := Ideal.Quotient.mk_surjective
    obtain ⟨a,ha⟩ := surj (Ideal.Quotient.mk p s)⁻¹
    have hb : 1 - a * s ∈ p := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_one, map_mul, ha, inv_mul_cancel₀ nz, sub_self]
    apply Submodule.mem_sup.mpr
    refine ⟨a * (s * f), Ideal.mul_mem_left I a hf, (1 - a * s) * f,
      Ideal.mul_mem_mul hb (Ideal.subset_span (Set.mem_singleton f)), ?_⟩
    ring
  · intro h
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp h
    let M : Ideal R :=
      { carrier := {z | ∃ b ∈ p, b * f = z}
        zero_mem' := ⟨0,p.zero_mem,zero_mul f⟩
        add_mem' := by
          rintro _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
          exact ⟨b + c,p.add_mem hb hc,add_mul b c f⟩
        smul_mem' := by
          rintro a _ ⟨b,hb,rfl⟩
          exact ⟨a * b,Ideal.mul_mem_left p a hb,mul_assoc a b f⟩ }
    have le : p * Ideal.span {f} ≤ M := by
      apply Ideal.mul_le.mpr
      intro b hb z hz
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hz
      exact ⟨c * b,Ideal.mul_mem_left p c hb,by ring⟩
    obtain ⟨b,hb,rfl⟩ := le hy
    refine ⟨1 - b,?_,?_⟩
    · intro hm
      have hone : (1 : R) ∈ p := by simpa using p.add_mem hm hb
      exact (inferInstance : p.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)
    · rw [sub_mul, one_mul, ← eq_sub_of_add_eq e]
      exact hx

end Q473Plus.Effect.Atlas.Query



