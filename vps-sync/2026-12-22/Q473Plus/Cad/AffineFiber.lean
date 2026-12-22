import Q473Plus.Cad.CosetFiber
namespace Q473Plus.Cad
variable {K k R T G : Type} [Field K] [Field k] [Algebra K k] [CommRing R] [Algebra K R]
    [CommRing T] [Algebra R T] [Algebra K T] [Group G]
def residueFiber (x : R →ₐ[K] K) : Set (T →ₐ[K] k) :=
  {z | ∀ a, z (algebraMap R T a) = algebraMap K k (x a)}
theorem affine_fiber (x : R →ₐ[K] K) (J : Subgroup G) (ρ : (k ≃ₐ[K] k) →* G)
    (e : ↥(residueFiber (k := k) (T := T) x) ≃ G ⧸ J)
    (gal : ∀ (s : k ≃ₐ[K] k) z, (e.symm (ρ s • e z)).val = s.toAlgHom.comp z.val) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k) (ψ : T →ₐ[K] A),
      (∀ z, ∃ g : G, g • y = z) ∧
      (∀ g : G, g ∈ J ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = ρ ω • y) ∧
      (∀ a, y (ψ (algebraMap R T a)) = algebraMap K k (x a)) := by
  classical
  let I : Ideal T := Ideal.span (Set.range fun a : R => algebraMap R T a - algebraMap K T (x a))
  let ψ := Ideal.Quotient.mkₐ K I
  have hh (z : (T ⧸ I) →ₐ[K] k) : z.comp ψ ∈ residueFiber x := by
    intro a
    have eq : ψ (algebraMap R T a - algebraMap K T (x a)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self a))
    rw [map_sub,sub_eq_zero] at eq
    rw [AlgHom.comp_apply,eq,ψ.commutes,z.commutes]
  let f := fun z => (⟨_,hh z⟩ : ↥(residueFiber (k := k) (T := T) x))
  have bij : Function.Bijective f := by
    constructor
    · intro u v huv
      apply AlgHom.ext
      intro a
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact DFunLike.congr_fun (congrArg Subtype.val huv) b
    · intro z
      have inc : I ≤ RingHom.ker z.val.toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨a,rfl⟩
        exact RingHom.mem_ker.mpr (by
          change z.val (_ - _) = 0
          rw [map_sub,z.property a,z.val.commutes,sub_self])
      exact ⟨Ideal.Quotient.liftₐ I z.val inc,Subtype.ext (AlgHom.ext fun _ => rfl)⟩
  let q := (Equiv.ofBijective f bij).trans e
  let y := q.symm (QuotientGroup.mk 1)
  letI := fiberAction q
  refine ⟨_,inferInstance,inferInstance,inferInstance,y,ψ,?_,fiber_stabilizer q,?_,hh y⟩
  · intro z
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (q z)
    refine ⟨g,?_⟩
    change q.symm (g • q (q.symm (QuotientGroup.mk 1))) = z
    rw [q.apply_symm_apply]
    change q.symm (QuotientGroup.mk (g * 1)) = z
    rw [mul_one,hg,q.symm_apply_apply]
  · intro s
    apply bij.1
    apply Subtype.ext
    have he : f (ρ s • y) = e.symm (ρ s • e (f y)) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change q (q.symm (ρ s • q y)) = ρ s • q y
      rw [q.apply_symm_apply]
    rw [he,gal]
    rfl
end Q473Plus.Cad
