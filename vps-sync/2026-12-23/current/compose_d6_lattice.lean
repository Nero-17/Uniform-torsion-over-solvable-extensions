import Mathlib

namespace Q473.CE74.D6Lattice

variable {X Y M N : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup M] [AddCommGroup N]

theorem reverse17931 (q : X →+ Y) (g : Y →+ X) (m : ℕ)
    (onto : Function.Surjective q) (left : ∀ x, g (q x) = m • x) :
    ∀ y, q (g y) = m • y := by
  intro y
  obtain ⟨x, rfl⟩ := onto y
  rw [left, map_nsmul]

theorem image17960 (u : M →+ N) (v : N →+ M) (m : ℕ)
    (left : ∀ x, v (u x) = m • x) (right : ∀ y, u (v y) = m • y)
    (cancel : Function.Injective (fun x : M => m • x)) (x : M) :
    x ∈ v.range ↔ ∃ y : N, m • y = u x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (right y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, cancel ?_⟩
    change m • v y = m • x
    rw [← map_nsmul, hy, left]

theorem reduction17961 (u : M →+ N) (v : N →+ M) (m : ℕ)
    (left : ∀ x, v (u x) = m • x) (right : ∀ y, u (v y) = m • y)
    (cancel : Function.Injective (fun x : M => m • x))
    (r : M →+ X) (s : N →+ Y) (q : X →+ Y) (W : AddSubgroup X)
    (sq : ∀ x, s (u x) = q (r x)) (ker : q.ker = W)
    (zero : ∀ y, s y = 0 ↔ ∃ z : N, m • z = y) (x : M) :
    x ∈ v.range ↔ r x ∈ W := by
  rw [image17960 u v m left right cancel, ← zero, sq, ← ker, AddMonoidHom.mem_ker]

theorem smith18030 {ι Q : Type*} [Fintype ι] [AddCommGroup Q]
    (ℓ D C : ℕ) (prime : ℓ.Prime) (pos : 0 < D) (bound : D ≤ C)
    (d : ι → ℕ) (smith : D = ∏ i, d i)
    (e : Q ≃+ ((i : ι) → ZMod (ℓ ^ (d i).factorization ℓ))) :
    Nat.card Q = ℓ ^ D.factorization ℓ ∧ D.factorization ℓ ≤ Nat.log ℓ C ∧
    ∀ y : Q, (ℓ ^ Nat.log ℓ C) • y = 0 := by
  have nz : ∀ i ∈ Finset.univ, d i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (smith ▸ pos.ne' : (∏ i, d i) ≠ 0)
  have small (a : ℕ) (ha : a ∣ D) : a.factorization ℓ ≤ Nat.log ℓ C := by
    apply Nat.le_log_of_pow_le prime.one_lt
    exact (Nat.le_of_dvd pos (dvd_trans (Nat.ordProj_dvd a ℓ) ha)).trans bound
  refine ⟨?_, small D (dvd_refl _), ?_⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_pi, smith, Nat.factorization_prod_apply nz]
    simp only [Nat.card_zmod, Finset.prod_pow_eq_pow_sum]
  · intro y
    apply e.injective
    rw [map_nsmul, map_zero]
    funext i
    have hi := small (d i) (by rw [smith]; exact Finset.dvd_prod_of_mem d (Finset.mem_univ i))
    change (ℓ ^ Nat.log ℓ C) • e y i = 0
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow ℓ hi), zero_mul]

theorem compose18031 {ι : Type*} [Fintype ι]
    (ℓ n D C : ℕ) (prime : ℓ.Prime) (pos : 0 < D) (bound : D ≤ C)
    (q α : X →+ Y) (g : Y →+ X) (W : AddSubgroup X)
    (onto : Function.Surjective q) (left : ∀ x, g (q x) = (ℓ ^ n) • x)
    (ker : q.ker = W) (overK : (X →+ X) → Prop)
    (compK : overK (g.comp α))
    (u a : M →+ N) (v : N →+ M) (r : M →+ X) (s : N →+ Y)
    (tleft : ∀ x, v (u x) = (ℓ ^ n) • x)
    (tright : (∀ y, q (g y) = (ℓ ^ n) • y) → ∀ y, u (v y) = (ℓ ^ n) • y)
    (cancel : Function.Injective (fun x : M => (ℓ ^ n) • x))
    (sq : ∀ x, s (u x) = q (r x))
    (zero : ∀ y, s y = 0 ↔ ∃ z : N, (ℓ ^ n) • z = y)
    (red : ∀ x, r (v (a x)) = g (α (r x)))
    (tors : ∀ x, (ℓ ^ n) • x = 0 ↔ ∃ z, r z = x)
    (killed : ∀ x ∈ W, (ℓ ^ n) • x = 0)
    (d : ι → ℕ) (smith : D = ∏ i, d i)
    (e : (N ⧸ a.range) ≃+ ((i : ι) → ZMod (ℓ ^ (d i).factorization ℓ))) :
    let b := Nat.log ℓ C
    let f := g.comp α
    let F := v.comp a
    let Λ := W.comap r
    (∀ y, q (g y) = (ℓ ^ n) • y) ∧
    (∀ x, x ∈ v.range ↔ ∃ y : N, (ℓ ^ n) • y = u x) ∧
    v.range = Λ ∧ Nat.card (N ⧸ a.range) = ℓ ^ D.factorization ℓ ∧
    D.factorization ℓ ≤ b ∧ (∀ y : N ⧸ a.range, (ℓ ^ b) • y = 0) ∧
    overK f ∧ (∀ x, r (F x) = f (r x)) ∧
    (∀ x ∈ Λ, (ℓ ^ b) • x ∈ F.range) ∧ F.range ≤ Λ ∧
    (∀ x ∈ W, ∃ z : X, (ℓ ^ n) • z = 0 ∧ f z = (ℓ ^ b) • x) ∧
    (∀ z : X, (ℓ ^ n) • z = 0 → f z ∈ W) := by
  intro b f F Λ
  have right := reverse17931 q g (ℓ ^ n) onto left
  have im := image17960 u v (ℓ ^ n) tleft (tright right) cancel
  have eq : v.range = Λ := by
    ext x
    exact reduction17961 u v (ℓ ^ n) tleft (tright right) cancel r s q W sq ker zero x
  obtain ⟨card, le, kill⟩ := smith18030 ℓ D C prime pos bound d smith e
  have lo : ∀ x ∈ Λ, (ℓ ^ b) • x ∈ F.range := by
    intro x hx
    rw [← eq] at hx
    obtain ⟨y, rfl⟩ := hx
    have hy : (ℓ ^ b) • y ∈ a.range := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' a.range ((ℓ ^ b) • y) = 0
      rw [map_nsmul]
      exact kill _
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, show v (a z) = (ℓ ^ b) • v y by rw [hz, map_nsmul]⟩
  have up : F.range ≤ Λ := by
    rw [← eq]
    rintro _ ⟨z, rfl⟩
    exact ⟨a z, rfl⟩
  have natural : ∀ x, r (F x) = f (r x) := red
  refine ⟨right, im, eq, card, le, kill, compK, natural, lo, up, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := (tors x).mp (killed x hx)
    obtain ⟨z, hz⟩ := lo y hx
    refine ⟨r z, (tors _).mpr ⟨z, rfl⟩, ?_⟩
    rw [← natural, hz, map_nsmul]
  · intro z hz
    obtain ⟨x, rfl⟩ := (tors z).mp hz
    rw [← natural]
    exact up (show F x ∈ F.range from ⟨x, rfl⟩)

end Q473.CE74.D6Lattice
