import Q473Plus.Effect.AbsoluteThreshold
namespace Q473Plus.Effect
variable {K S J Ω : Type} [Field K] [Field S] [Algebra K S] [Field Ω] [Algebra K Ω]
    (A : J → Subalgebra K S) (h t : J → Sˣ)
abbrev ChartPoint (Ω : Type) [Field Ω] [Algebra K Ω] := Σ j, A j →ₐ[K] Ω

def sectionAtPoint (x : ChartPoint A Ω) := tupleEval A x.1 x.2

@[reducible] def sectionTopology (Ω : Type) [Field Ω] [Algebra K Ω] : TopologicalSpace (ChartPoint A Ω) where
  IsOpen U := ∀ x ∈ U, ∃ d, ∃ s ∈ tupleSpace A h t d,
    sectionAtPoint A x s ≠ 0 ∧ ∀ y : ChartPoint A Ω, sectionAtPoint A y s ≠ 0 → y ∈ U
  isOpen_univ := fun x _ => ⟨_,1,tuple_one A h t,by rw [map_one]; exact one_ne_zero,
    fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hu hv x hx
    obtain ⟨d,s,hs,sx,su⟩ := hu x hx.1
    obtain ⟨e,r,hr,rx,rv⟩ := hv x hx.2
    refine ⟨d+e,s*r,tuple_mul A h t d e (Submodule.mul_mem_mul hs hr),?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero sx rx
    intro y hy
    rw [map_mul,mul_ne_zero_iff] at hy
    exact ⟨su y hy.1,rv y hy.2⟩
  isOpen_sUnion := by
    intro C hc x hx
    obtain ⟨U,hu,xu⟩ := Set.mem_sUnion.mp hx
    obtain ⟨d,s,hs,sx,su⟩ := hc U hu x xu
    exact ⟨d,s,hs,sx,fun y hy => Set.mem_sUnion.mpr ⟨U,hu,su y hy⟩⟩

theorem zero_closed (Ω : Type) [Field Ω] [Algebra K Ω] (d) (s) (hs : s ∈ tupleSpace A h t d) :
    letI := sectionTopology A h t Ω
    IsClosed {x : ChartPoint A Ω | sectionAtPoint A x s = 0} := by
  letI := sectionTopology A h t Ω
  exact ⟨fun _ hx => ⟨d,s,hs,hx,fun _ hy => hy⟩⟩

theorem section_irreducible (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (j : J) [Algebra.FiniteType K (A j)] :
    letI := sectionTopology A h t Ω
    PreirreducibleSpace (ChartPoint A Ω) := by
  letI := sectionTopology A h t Ω
  refine ⟨?_⟩
  rintro U V hu hv ⟨x,_,hx⟩ ⟨y,_,hy⟩
  obtain ⟨d,s,hs,sx,su⟩ := hu x hx
  obtain ⟨e,r,hr,ry,rv⟩ := hv y hy
  have nz (w) (a) (ha : a ∈ tupleSpace A h t w) (p : ChartPoint A Ω)
      (hp : sectionAtPoint A p a ≠ 0) : a.1 ≠ 0 := by
    intro he
    have eq : a = 0 := tuple_injective A h t w ha (Submodule.zero_mem _) he
    exact hp (by rw [eq,map_zero])
  have ex : ∃ z : ChartPoint A Ω, sectionAtPoint A z (s*r) ≠ 0 := by
    by_contra! he
    have eq := tuple_faithful A h t (fun z : ChartPoint A Ω => z.1) (fun z => z.2) j
      (fun u hu => affine_separates (K := K) Ω u (fun v => hu ⟨j,v⟩ rfl)) (d+e)
      (s*r) (tuple_mul A h t d e (Submodule.mul_mem_mul hs hr)) he
    exact mul_ne_zero (nz d s hs x sx) (nz e r hr y ry) (congrArg Prod.fst eq)
  obtain ⟨z,hz⟩ := ex
  rw [map_mul,mul_ne_zero_iff] at hz
  exact ⟨z,Set.mem_univ _,su z hz.1,rv z hz.2⟩
end Q473Plus.Effect
