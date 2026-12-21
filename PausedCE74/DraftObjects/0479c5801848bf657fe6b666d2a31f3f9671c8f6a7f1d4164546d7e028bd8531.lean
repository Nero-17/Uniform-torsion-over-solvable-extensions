import Q473TateDescent9
import Q473TateDescent10

namespace Q473Plus.Cad

theorem tate10ActualTower
    {k K Ω G R V : Type*} [Field k] [Field K] [Field Ω] [Group G]
    [Algebra ℚ k] [Algebra ℚ K] [Algebra k K] [IsScalarTower ℚ k K]
    [Algebra k Ω] [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    [Ring R] [AddCommGroup V] [Module R V]
    [TopologicalSpace G] [IsTopologicalGroup G] [DistribMulAction G V]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)
    (τ : tate10Fixing i →* G) (c : G)
    (comm : ∀ s : tate10Fixing i, τ s * c = c * ρ s.val)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (L : AddSubgroup V) [DistribMulAction G (V ⧸ L)]
    (act : ∀ g : G, ∀ x : V, (QuotientAddGroup.mk (g • x) : V ⧸ L) =
      g • (QuotientAddGroup.mk x : V ⧸ L))
    (u : V ≃ₗ[R] V) (lat : ∀ x, u x ∈ L ↔ x ∈ L)
    (inter : ∀ g : G, ∀ x : V, u (g • x) = (MulAut.conj c) g • u x)
    (hc : IsClosed (((tate10Fixing i).map ρ) : Set G)) :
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
  obtain ⟨hle, _, hn, hb⟩ := tate10DescentIndex i ρ τ c comm d hd
  refine ⟨hle, hn, hb, ?_⟩
  have eq : τ.range = ((tate10Fixing i).map ρ).map (MulAut.conj c).toMonoidHom := by
    have h := (tate10FiberTransport i ρ τ c comm d hd).1
    rw [Subgroup.map_map] at h ⊢
    exact h
  have he : Continuous (MulAut.conj c) := by
    change Continuous (fun g : G => c * g * c⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hi : Continuous (MulAut.conj c).symm := by
    change Continuous (fun g : G => c⁻¹ * g * c)
    exact (continuous_const.mul continuous_id).mul continuous_const
  rw [eq]
  exact quotientTowerDescent9 L act u lat (MulAut.conj c) he hi inter _ hc

end Q473Plus.Cad
