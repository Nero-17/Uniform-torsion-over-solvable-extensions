import FiniteRigidity53

namespace Q473Plus.Cad

variable {R V M G : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DistribMulAction G V] [DistribMulAction G M]

/-- A quotient presentation q of V by the lattice ker q. The very same
linear map descends and transports every closed-derived fixed layer. -/
theorem quotientTowerFiber9 (q : V →+ M) (sur : Function.Surjective q)
    (act : ∀ g : G, ∀ x : V, q (g • x) = g • q x)
    (u : V ≃ₗ[R] V) (lat : ∀ x, u x ∈ q.ker ↔ x ∈ q.ker)
    (e : G ≃* G) (he : Continuous e) (hi : Continuous e.symm)
    (inter : ∀ g : G, ∀ x : V, u (g • x) = e g • u x)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    ∃ w : M ≃+ M, (∀ x, w (q x) = q (u x)) ∧
      (∀ g : G, ∀ y : M, w (g • y) = e g • w y) ∧
      ∃ (a : Antitone (D H)) (b : Antitone (D (H.map e.toMonoidHom)))
        (f : ∀ n, ↥(fixed53 (M := M) (D H n)) ≃+
          ↥(fixed53 (M := M) (D (H.map e.toMonoidHom) n))),
        (∀ n x, (f n x).val = w x.val) ∧
        ∀ i j (ij : i ≤ j) x, f j (fixed53Inclusion _ a ij x) =
          fixed53Inclusion _ b ij (f i x) := by
  classical
  let s : M → V := fun y => Classical.choose (sur y)
  have hs (y : M) : q (s y) = y := Classical.choose_spec (sur y)
  have eq (x y : V) : q (u x) = q (u y) ↔ q x = q y := by
    have h := lat (x - y)
    change q (u (x - y)) = 0 ↔ q (x - y) = 0 at h
    simpa only [map_sub, sub_eq_zero] using h
  let t : M → M := fun y => q (u (s y))
  have lift (x : V) : t (q x) = q (u x) := (eq _ _).mpr (hs _)
  have add (x y : M) : t (x + y) = t x + t y := by
    obtain ⟨v, rfl⟩ := sur x
    obtain ⟨z, rfl⟩ := sur y
    rw [← map_add q, lift, map_add u, map_add q, lift, lift]
  have bij : Function.Bijective t := by
    constructor
    · intro x y h
      exact (hs x).symm.trans (((eq (s x) (s y)).mp h).trans (hs y))
    · intro y
      obtain ⟨x, rfl⟩ := sur y
      exact ⟨q (u.symm x), (lift _).trans (congrArg q (u.apply_symm_apply x))⟩
  let w : M ≃+ M := { Equiv.ofBijective t bij with map_add' := add }
  have hw (g : G) (y : M) : w (g • y) = e g • w y := by
    obtain ⟨x, rfl⟩ := sur y
    change t (g • q x) = e g • t (q x)
    rw [← act, lift, inter, act, lift]
  exact ⟨w, lift, hw, finiteRigidity53 H hc e he hi w hw⟩

end Q473Plus.Cad

