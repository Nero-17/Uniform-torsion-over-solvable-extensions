import Q473TateDescent9

namespace Q473Plus.Cad

variable {R V G : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DistribMulAction G V]

/-- V is the integral lattice itself. -/
def tripleLattice9 (V : Type*) [AddCommGroup V] : AddSubgroup V :=
  (show V →+ V from
    { toFun := fun x => x + x + x
      map_zero' := by simp
      map_add' := by intros; abel }).range

theorem tripleStable9 (f : V →+ V) {x : V} (hx : x ∈ tripleLattice9 V) :
    f x ∈ tripleLattice9 V := by
  obtain ⟨y, hy⟩ := hx
  change y + y + y = x at hy
  subst x
  refine ⟨f y, ?_⟩
  change f y + f y + f y = f (y + y + y)
  simp only [map_add]

theorem tripleAction9 (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :
    ∃ _a : DistribMulAction G (V ⧸ tripleLattice9 V),
      ∀ (g : G) (x : V), (QuotientAddGroup.mk (g • x) : V ⧸ tripleLattice9 V) =
        g • (QuotientAddGroup.mk x : V ⧸ tripleLattice9 V) := by
  let L := tripleLattice9 V
  let q := QuotientAddGroup.mk' L
  let s (g : G) : V →+ V :=
    { toFun := fun x => g • x
      map_zero' := smul_zero g
      map_add' := smul_add g }
  let t (g : G) : (V ⧸ L) →+ (V ⧸ L) :=
    QuotientAddGroup.lift L (q.comp (s g)) (by
      intro x hx
      change (QuotientAddGroup.mk (s g x) : V ⧸ L) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact tripleStable9 (s g) hx)
  have eval (g : G) (x : V) : t g (q x) = q (g • x) := rfl
  have sur : Function.Surjective q := by
    intro y
    exact Quotient.inductionOn y (fun x => ⟨x, rfl⟩)
  let a : DistribMulAction G (V ⧸ L) :=
    { smul := fun g y => t g y
      one_smul := by
        intro y
        obtain ⟨x, rfl⟩ := sur y
        change t 1 (q x) = q x
        rw [eval, one_smul]
      mul_smul := by
        intro g h y
        obtain ⟨x, rfl⟩ := sur y
        change t (g * h) (q x) = t g (t h (q x))
        rw [eval, eval, eval, mul_smul]
      smul_zero := fun g => map_zero (t g)
      smul_add := fun g => map_add (t g) }
  exact ⟨a, fun g x => (eval g x).symm⟩

theorem tripleActual9 (u : V ≃ₗ[R] V)
    (e : G ≃* G) (he : Continuous e) (hi : Continuous e.symm)
    (inter : ∀ g : G, ∀ x : V, u (g • x) = e g • u x)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    let M := V ⧸ tripleLattice9 V
    ∃ _a : DistribMulAction G M,
      (∀ (g : G) (x : V), (QuotientAddGroup.mk (g • x) : V ⧸ tripleLattice9 V) =
        g • (QuotientAddGroup.mk x : V ⧸ tripleLattice9 V)) ∧
      (∀ x : V, (QuotientAddGroup.mk x : V ⧸ tripleLattice9 V) = 0 ↔
        ∃ y : V, y + y + y = x) ∧
      ∃ w : M ≃+ M,
      (∀ x : V, w (QuotientAddGroup.mk x) = QuotientAddGroup.mk (u x)) ∧
      (∀ g : G, ∀ y : M, w (g • y) = e g • w y) ∧
      ∃ (a : Antitone (D H)) (b : Antitone (D (H.map e.toMonoidHom)))
        (f : ∀ n, ↥(fixed53 (M := M) (D H n)) ≃+
          ↥(fixed53 (M := M) (D (H.map e.toMonoidHom) n))),
        (∀ n x, (f n x).val = w x.val) ∧
        ∀ i j (ij : i ≤ j) x, f j (fixed53Inclusion _ a ij x) =
          fixed53Inclusion _ b ij (f i x) := by
  obtain ⟨a, act⟩ := tripleAction9 G V
  letI := a
  have lat (x : V) : u x ∈ tripleLattice9 V ↔ x ∈ tripleLattice9 V := by
    constructor
    · intro hx
      have h : u.symm (u x) ∈ tripleLattice9 V :=
        tripleStable9 u.symm.toLinearMap.toAddMonoidHom hx
      simpa using h
    · exact fun hx => tripleStable9 u.toLinearMap.toAddMonoidHom hx
  have zeroFiber (x : V) : (QuotientAddGroup.mk x : V ⧸ tripleLattice9 V) = 0 ↔
      ∃ y : V, y + y + y = x := by
    rw [QuotientAddGroup.eq_zero_iff]
    rfl
  exact ⟨a, act, zeroFiber, quotientTowerDescent9 (tripleLattice9 V) act u lat e he hi inter H hc⟩

end Q473Plus.Cad


