import Q473Plus.Volume.PeriodCoverModel
import Q473Plus.Cad.Index
import Q473Plus.Cad.Tower
open Filter Set
namespace Q473Plus.Volume
open Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

theorem normal_tower_growth (H : Subgroup G) (closed : IsClosed (H : Set G))
    (inf : H.index = 0) (U : ℕ → Subgroup G) [∀ j, (U j).Normal]
    (op : ∀ j, IsOpen (U j : Set G)) (anti : Antitone U)
    (sep : ∀ x, (∀ j, x ∈ U j) → x = 1)
    {P : ℕ → ℝ → Prop}
    (model : ResolutionTower p (fun j => H ⊔ U j) P) :
    ∃ b : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∃ v, P j v ∧
      c * ((H ⊔ U j).index : ℝ) ≤ v * ((H ⊔ U j).relIndex (H ⊔ U b) : ℝ) := by
  let T := fun j => H ⊔ U j
  have ot (j) : IsOpen (T j : Set G) :=
    (T j).isOpen_of_mem_nhds (Filter.mem_of_superset ((op j).mem_nhds (U j).one_mem)
      (show (U j : Set G) ⊆ (T j : Set G) from fun _ hx => (show U j ≤ T j from le_sup_right) hx))
  have at' : Antitone T := fun _ _ h => sup_le_sup_left (anti h) _
  have fi (j) : (T j).FiniteIndex := by
    let D : OpenSubgroup G := ⟨T j,ot j⟩
    have : Finite (G ⧸ D.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ D.isOpen
    exact D.finiteIndex_of_finite_quotient
  have inter := thickening_inter H U closed (fun j => (U j).isClosed_of_isOpen (op j)) anti sep
  have sub (x : G) (hx : ∀ j, x ∈ T j) : x ∈ H := by
    change x ∈ (H : Set G)
    rw [← inter, mem_iInter]
    intro j
    obtain ⟨y,hy,z,hz,eq⟩ := Subgroup.mem_sup_of_normal_right.mp (hx j)
    exact ⟨y,hy,by rwa [← eq, inv_mul_cancel_left]⟩
  have sur : Function.Surjective (⊤ : Subgroup G).subtype := fun x => ⟨⟨x,trivial⟩,rfl⟩
  have : ∀ j, ((T j).comap (⊤ : Subgroup G).subtype).FiniteIndex := fun j => by
    have := fi j
    infer_instance
  have grow := geometric_index_growth ⊤ H (fun x => ⟨1,H.one_mem,trivial⟩) inf T at' sub
  simp only [Subgroup.index_comap_of_surjective _ sur] at grow
  have geom : GeometricTower p T P := model.toGeometric
  cases geom with
  | betti ρ he hr K eq u br range f hbr span dense models =>
    obtain ⟨b,st,build⟩ := ((geometry_boundary ρ he hr K T ot at' eq u br range f hbr span
      grow dense).and models).exists
    obtain ⟨v,geo,prop⟩ := build st.1
    obtain ⟨a,ha,hv⟩ := EReal.exists_between_coe_real (st.2 v geo).toBoundary.positive
    have pos : 0 < a := by exact_mod_cast ha
    have := fi b
    have bp : 0 < ((T b).index : ℝ) := by exact_mod_cast (Subgroup.index_pos (H := T b))
    refine ⟨b,a / (T b).index,div_pos pos bp,?_⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((eventually_lt_of_lt_liminf hv).and prop)
    filter_upwards [eventually_ge_atTop (b+k)] with j hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ j by omega)
    obtain ⟨lt,hp⟩ := hk n (by omega)
    refine ⟨v n,hp,?_⟩
    change a / (T b).index * ((T (b+n)).index : ℝ) ≤ v n * ((T (b+n)).relIndex (T b) : ℝ)
    rw [← Subgroup.relIndex_mul_index (at' (Nat.le_add_right b n)),Nat.cast_mul]
    calc
      _ = a * ((T (b+n)).relIndex (T b) : ℝ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (EReal.coe_lt_coe_iff.mp lt).le (by positivity)
end Q473Plus.Volume

