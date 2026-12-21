import Q473TateFiber10

namespace Q473Plus.Cad

private theorem descent10Index {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (H : Subgroup B) :
    (H.comap f).index = H.index := by
  classical
  let F : (A ⧸ H.comap f) → (B ⧸ H) := fun x => QuotientGroup.mk (f x.out)
  have eval (a : A) : F (QuotientGroup.mk a) = QuotientGroup.mk (f a) := by
    change QuotientGroup.mk (f (QuotientGroup.mk a : A ⧸ H.comap f).out) = _
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk a : A ⧸ H.comap f))
  have inj : Function.Injective F := by
    intro x y h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [eval, eval] at h
    have hh := QuotientGroup.eq.mp h
    rw [← map_inv, ← map_mul] at hh
    exact QuotientGroup.eq.mpr hh
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨_, eval a⟩
  exact Nat.card_congr (Equiv.ofBijective F ⟨inj, surj⟩)

theorem tate10DescentIndex
    {k K Ω G : Type*} [Field k] [Field K] [Field Ω] [Group G]
    [Algebra ℚ k] [Algebra ℚ K] [Algebra k K] [IsScalarTower ℚ k K]
    [Algebra k Ω] [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)
    (τ : tate10Fixing i →* G) (c : G)
    (comm : ∀ u : tate10Fixing i, τ u * c = c * ρ u.val)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d) :
    let transport := (MulAut.conj c).toMonoidHom.comp ρ.range.subtype
    τ.range ≤ transport.range ∧
    (τ.range.comap transport.range.subtype).index =
      ((tate10Fixing i).map ρ.rangeRestrict).index ∧
    (τ.range.comap transport.range.subtype).index ≠ 0 ∧
    (τ.range.comap transport.range.subtype).index ≤ d := by
  let transport := (MulAut.conj c).toMonoidHom.comp ρ.range.subtype
  obtain ⟨hr, hc, hn, hb⟩ := tate10FiberTransport i ρ τ c comm d hd
  have e : (τ.range.comap transport).index =
      (τ.range.comap transport.range.subtype).index :=
    descent10Index transport.rangeRestrict transport.rangeRestrict_surjective
      (τ.range.comap transport.range.subtype)
  refine ⟨?_, e.symm.trans (congrArg Subgroup.index hc), e ▸ hn, e ▸ hb⟩
  rw [hr]
  rintro x ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

end Q473Plus.Cad
