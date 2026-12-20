import Q473TateFiber9

namespace Q473Plus.Cad

variable {R V G : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DistribMulAction G V]

/-- A lattice-preserving intertwiner on V induces a single compatible
change of coordinates on all fixed layers of the additive quotient. -/
theorem quotientTowerDescent9 (L : AddSubgroup V) [DistribMulAction G (V ⧸ L)]
    (act : ∀ g : G, ∀ x : V, (QuotientAddGroup.mk (g • x) : V ⧸ L) =
      g • (QuotientAddGroup.mk x : V ⧸ L))
    (u : V ≃ₗ[R] V) (lat : ∀ x, u x ∈ L ↔ x ∈ L)
    (e : G ≃* G) (he : Continuous e) (hi : Continuous e.symm)
    (inter : ∀ g : G, ∀ x : V, u (g • x) = e g • u x)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    ∃ w : (V ⧸ L) ≃+ (V ⧸ L),
      (∀ x : V, w (QuotientAddGroup.mk x) = QuotientAddGroup.mk (u x)) ∧
      (∀ g : G, ∀ y : V ⧸ L, w (g • y) = e g • w y) ∧
      ∃ (a : Antitone (D H)) (b : Antitone (D (H.map e.toMonoidHom)))
        (f : ∀ n, ↥(fixed53 (M := V ⧸ L) (D H n)) ≃+
          ↥(fixed53 (M := V ⧸ L) (D (H.map e.toMonoidHom) n))),
        (∀ n x, (f n x).val = w x.val) ∧
        ∀ i j (ij : i ≤ j) x, f j (fixed53Inclusion _ a ij x) =
          fixed53Inclusion _ b ij (f i x) := by
  have sur : Function.Surjective (QuotientAddGroup.mk' L) := by
    intro y
    exact Quotient.inductionOn y (fun x => ⟨x, rfl⟩)
  have ker : ∀ x, u x ∈ (QuotientAddGroup.mk' L).ker ↔
      x ∈ (QuotientAddGroup.mk' L).ker := by
    intro x
    change (QuotientAddGroup.mk (u x) : V ⧸ L) = 0 ↔
      (QuotientAddGroup.mk x : V ⧸ L) = 0
    rw [QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    exact lat x
  exact quotientTowerFiber9 (QuotientAddGroup.mk' L) sur act u ker e he hi inter H hc

end Q473Plus.Cad
