import TowerVol24CoordinateOpenPush

open Set TopologicalSpace
namespace Q473Plus.Cad

variable {Y Z D G : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D] [Group G] [Finite G] [MulAction G Y]

theorem tower473_closed_orbit_open (q : Y → Z) (hc : IsClosedMap q)
    (hs : Function.Surjective q)
    (act : ∀ g : G, Continuous (fun y : Y => g • y))
    (orb : ∀ y z, q y = q z ↔ ∃ g : G, g • y = z) :
    IsOpenMap q := by
  intro U hu
  have sat : q ⁻¹' (q '' U) = ⋃ g : G, (fun y : Y => g • y) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨g, hg⟩ := (orb y z).mp e.symm
      exact mem_iUnion.mpr ⟨g, show g • y ∈ U from hg.symm ▸ hz⟩
    · intro h
      obtain ⟨g, hg⟩ := mem_iUnion.mp h
      exact ⟨g • y, hg, ((orb y (g • y)).mpr ⟨g, rfl⟩).symm⟩
  have h : IsOpen (q ⁻¹' (q '' U)) := by
    rw [sat]
    exact isOpen_iUnion fun g => hu.preimage (act g)
  have he : q '' (q ⁻¹' (q '' U))ᶜ = (q '' U)ᶜ := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, rfl⟩ := hs z
      exact ⟨y, hz, rfl⟩
  have hclosed := hc _ h.isClosed_compl
  rw [he] at hclosed
  exact isClosed_compl_iff.mp hclosed

def tower473_restrict (q : Y → Z) (H : Set Y) : H → ↥(q '' H) :=
  fun y => ⟨q y.val, y.val, y.property, rfl⟩

theorem tower473_restrict_open (q : Y → Z) (H : Set Y)
    (hc : IsClosedMap q) (hs : Function.Surjective q)
    (act : ∀ g : G, Continuous (fun y : Y => g • y))
    (orb : ∀ y z, q y = q z ↔ ∃ g : G, g • y = z)
    (stable : ∀ g : G, ∀ y ∈ H, g • y ∈ H) :
    IsOpenMap (tower473_restrict q H) := by
  intro U hu
  obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp hu
  have eq : tower473_restrict q H '' U =
      (Subtype.val : ↥(q '' H) → Z) ⁻¹' (q '' V) := by
    rw [← he]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, rfl⟩
    · rintro ⟨y, hy, ey⟩
      obtain ⟨w, hw, ew⟩ := z.property
      obtain ⟨g, hg⟩ := (orb w y).mp (ew.trans ey.symm)
      have h : y ∈ H := hg ▸ stable g w hw
      exact ⟨⟨y,h⟩, hy, Subtype.ext ey⟩
  rw [eq]
  exact (tower473_closed_orbit_open q hc hs act orb V hv).preimage continuous_subtype_val

structure Tower473BoundaryChart (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D]
    (H : Set Y) (j : Y → D) where
  Z : Type
  [top : TopologicalSpace Z]
  G : Type
  [group : Group G]
  [finite : Finite G]
  [action : MulAction G Y]
  q : Y → Z
  cont : Continuous q
  closed : IsClosedMap q
  onto : Function.Surjective q
  act : ∀ g : G, Continuous (fun y : Y => g • y)
  orb : ∀ y z, q y = q z ↔ ∃ g : G, g • y = z
  stable : ∀ g : G, ∀ y ∈ H, g • y ∈ H
  e : ↥(q '' H) → D
  emb : Topology.IsOpenEmbedding e
  fac : ∀ y : H, j y.val = e (tower473_restrict q H y)

theorem tower473_boundary_chart {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {H : Set A} {j : A → B} (c : Tower473BoundaryChart A B H j) :
    ContinuousOn j H ∧ IsOpen (j '' H) := by
  letI := c.top
  letI := c.group
  letI := c.finite
  letI := c.action
  have hr : Continuous (tower473_restrict c.q H) :=
    (c.cont.comp (continuous_subtype_val : Continuous (Subtype.val : H → A))).subtype_mk
      (fun y : H => ⟨y.val, y.property, rfl⟩)
  constructor
  · apply continuousOn_iff_continuous_restrict.mpr
    exact (c.emb.continuous.comp hr).congr (fun y => (c.fac y).symm)
  · have eq : j '' H = c.e '' (tower473_restrict c.q H '' univ) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨⟨y,hy⟩, mem_univ _, rfl⟩, (c.fac ⟨y,hy⟩).symm⟩
      · rintro ⟨_, ⟨y, _, rfl⟩, rfl⟩
        exact ⟨y.val, y.property, c.fac y⟩
    rw [eq]
    exact c.emb.isOpenMap _ (tower473_restrict_open c.q H c.closed c.onto
      c.act c.orb c.stable _ isOpen_univ)

theorem tower473_restricted_quotient_push {X D I : Type} [TopologicalSpace X]
    [TopologicalSpace D] [NoetherianSpace D]
    (ι : D → X) (emb : Topology.IsClosedEmbedding ι)
    {k : Type} [Field k] {J : Type} (σ : J → Type) (coord : ∀ i, σ i)
    (j : ∀ i, PrimeSpectrum (MvPolynomial (σ i) k) → D)
    (charts : ∀ i, Tower473BoundaryChart (PrimeSpectrum (MvPolynomial (σ i) k)) D
      {y | MvPolynomial.X (coord i) ∈ y.asIdeal} (j i))
    (atlas : ∀ p : D, ∃ i : J, ∃ y : PrimeSpectrum (MvPolynomial (σ i) k),
      MvPolynomial.X (coord i) ∈ y.asIdeal ∧ j i y = p)
    (marked : Finset (irreducibleComponents D))
    (U : I → Set X) (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    {R : X → Type} [∀ x, CommRing (R x)] (f : I → ∀ x, R x)
    (reg : ∀ i x, x ∈ U i → ∀ y : R x, f i x * y = 0 → y = 0)
    (off : ∀ i x, x ∈ U i → x ∉ Set.range ι → IsUnit (f i x))
    (glue : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ u : (R x)ˣ, f i x = ↑u * f j x) :
    let M := ι '' {x : D | ∃ c ∈ marked, x ∈ c.val}
    let N := ι '' {x : D | ∃ c : irreducibleComponents D, c ∉ marked ∧ x ∈ c.val}
    (∀ a, IsOpen (towerVol24Refined U M N a)) ∧
    (∀ x, ∃ a, x ∈ towerVol24Refined U M N a) ∧
    (∀ a x, x ∈ towerVol24Refined U M N a →
      ∀ y : R x, towerVol24Equation f a x * y = 0 → y = 0) ∧
    (∀ a b x, x ∈ towerVol24Refined U M N a → x ∈ towerVol24Refined U M N b →
      ∃ u : (R x)ˣ, towerVol24Equation f a x = ↑u * towerVol24Equation f b x) := by
  exact tower_vol24_coordinate_open_push ι emb σ coord j
    (fun i => (tower473_boundary_chart (charts i)).1)
    (fun i => (tower473_boundary_chart (charts i)).2)
    atlas marked U op cover f reg off glue

end Q473Plus.Cad
