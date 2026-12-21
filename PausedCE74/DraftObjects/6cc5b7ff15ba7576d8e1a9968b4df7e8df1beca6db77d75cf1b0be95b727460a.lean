import Q473TateActual10
namespace Q473Plus.Cad
theorem tate10ResidueFiber
    {k K Ω G R V : Type*} [Field k] [Field K] [Field Ω] [Group G]
    [Algebra ℚ k] [Algebra ℚ K] [Algebra k K] [IsScalarTower ℚ k K]
    [Algebra k Ω] [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    [Ring R] [AddCommGroup V] [Module R V]
    [TopologicalSpace G] [IsTopologicalGroup G] [DistribMulAction G V]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)
    (c : G)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (L : AddSubgroup V) [DistribMulAction G (V ⧸ L)]
    (act : ∀ g : G, ∀ x : V, (QuotientAddGroup.mk (g • x) : V ⧸ L) =
      g • (QuotientAddGroup.mk x : V ⧸ L))
    (u : V ≃ₗ[R] V) (lat : ∀ x, u x ∈ L ↔ x ∈ L)
    (inter : ∀ g : G, ∀ x : V, u (g • x) = (MulAut.conj c) g • u x)
    (hc : IsClosed (((tate10Fixing i).map ρ) : Set G)) :
    let τ := (MulAut.conj c).toMonoidHom.comp (ρ.comp (tate10Fixing i).subtype)
    let transport := (MulAut.conj c).toMonoidHom.comp ρ.range.subtype
    let H := (tate10Fixing i).map ρ
    τ.range ≤ transport.range ∧
    (τ.range.comap transport.range.subtype).index ≠ 0 ∧
    (τ.range.comap transport.range.subtype).index ≤ d ∧
    ∃ w : (V ⧸ L) ≃+ (V ⧸ L),
      (∀ x : V, w (QuotientAddGroup.mk x) = QuotientAddGroup.mk (u x)) ∧
      (∀ g : G, ∀ y : V ⧸ L, w (g • y) = (MulAut.conj c) g • w y) ∧
      ∃ (a : Antitone (D H)) (b : Antitone (D τ.range))
        (f : ∀ n, ↥(fixed53 (M := V ⧸ L) (D H n)) ≃+
          ↥(fixed53 (M := V ⧸ L) (D τ.range n))),
        (∀ n x, (f n x).val = w x.val) ∧
        ∀ m n (mn : m ≤ n) x, f n (fixed53Inclusion _ a mn x) =
          fixed53Inclusion _ b mn (f m x) := by
  let τ := (MulAut.conj c).toMonoidHom.comp (ρ.comp (tate10Fixing i).subtype)
  have comm : ∀ s : tate10Fixing i, τ s * c = c * ρ s.val := by
    intro s
    change c * ρ s.val * c⁻¹ * c = c * ρ s.val
    rw [mul_assoc, inv_mul_cancel, mul_one]
  exact tate10ActualTower i ρ τ c comm d hd L act u lat inter hc

end Q473Plus.Cad
