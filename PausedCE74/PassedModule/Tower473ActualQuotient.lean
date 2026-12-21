import Tower473RestrictedQuotient

open Set TopologicalSpace
namespace Q473Plus.Cad

variable {Y Z D G : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D] [Group G] [Finite G] [MulAction G Y]

def tower473_chart_of_preimage (q : Y → Z) (H : Set Y) (B : Set Z)
    (hb : ∀ y, y ∈ H ↔ q y ∈ B)
    (cont : Continuous q) (closed : IsClosedMap q) (onto : Function.Surjective q)
    (act : ∀ g : G, Continuous (fun y : Y => g • y))
    (orb : ∀ y z, q y = q z ↔ ∃ g : G, g • y = z)
    (e : B → D) (emb : Topology.IsOpenEmbedding e) (j : Y → D)
    (fac : ∀ y : H, j y.val = e ⟨q y.val, (hb _).mp y.property⟩) :
    Tower473BoundaryChart Y D H j := by
  have image_eq : B = q '' H := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := onto z
      exact ⟨y, (hb y).mpr hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hb y).mp hy
  subst B
  refine { Z := Z, top := inferInstance, G := G, group := inferInstance,
           finite := inferInstance, action := inferInstance, q := q,
           cont := cont, closed := closed, onto := onto, act := act, orb := orb,
           stable := ?_, e := e, emb := emb, fac := fac }
  intro g y hy
  apply (hb _).mpr
  rw [← (orb y (g • y)).mpr ⟨g, rfl⟩]
  exact (hb y).mp hy

variable {A k σ : Type} [CommRing A] [Field k]

theorem tower473_root_preimage (φ : A →+* MvPolynomial σ k)
    (a : A) (i : σ) (n : ℕ) (hn : 0 < n)
    (hp : φ a = MvPolynomial.X i ^ n) (y : PrimeSpectrum (MvPolynomial σ k)) :
    MvPolynomial.X i ∈ y.asIdeal ↔ a ∈ (PrimeSpectrum.comap φ y).asIdeal := by
  change MvPolynomial.X i ∈ y.asIdeal ↔ φ a ∈ y.asIdeal
  rw [hp]
  constructor
  · intro hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact y.asIdeal.mul_mem_left _ hx
  · clear hp hn
    induction n with
    | zero =>
      rw [pow_zero]
      intro h
      simpa only [mul_one] using y.asIdeal.mul_mem_left (MvPolynomial.X i) h
    | succ m ih =>
      rw [pow_succ]
      intro h
      exact (y.isPrime.mem_or_mem h).elim ih id

noncomputable def tower473_spectrum_chart {F : Type} [Group F] [Finite F]
    [MulAction F (PrimeSpectrum (MvPolynomial σ k))]
    (φ : A →+* MvPolynomial σ k) (a : A) (i : σ) (n : ℕ) (hn : 0 < n)
    (hp : φ a = MvPolynomial.X i ^ n)
    (closed : IsClosedMap (PrimeSpectrum.comap φ))
    (onto : Function.Surjective (PrimeSpectrum.comap φ))
    (act : ∀ g : F, Continuous (fun y : PrimeSpectrum (MvPolynomial σ k) => g • y))
    (orb : ∀ y z, PrimeSpectrum.comap φ y = PrimeSpectrum.comap φ z ↔
      ∃ g : F, g • y = z)
    (e : {z : PrimeSpectrum A // a ∈ z.asIdeal} → D)
    (emb : Topology.IsOpenEmbedding e) (j : PrimeSpectrum (MvPolynomial σ k) → D)
    (fac : ∀ y : {y : PrimeSpectrum (MvPolynomial σ k) // MvPolynomial.X i ∈ y.asIdeal},
      j y.val = e ⟨PrimeSpectrum.comap φ y.val,
        (tower473_root_preimage φ a i n hn hp y.val).mp y.property⟩) :
    Tower473BoundaryChart (PrimeSpectrum (MvPolynomial σ k)) D
      {y | MvPolynomial.X i ∈ y.asIdeal} j :=
  tower473_chart_of_preimage (PrimeSpectrum.comap φ)
    {y | MvPolynomial.X i ∈ y.asIdeal} {z | a ∈ z.asIdeal}
    (tower473_root_preimage φ a i n hn hp) (PrimeSpectrum.continuous_comap φ)
    closed onto act orb e emb j fac

end Q473Plus.Cad
