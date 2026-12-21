import Q473Plus.Leading.Periodic
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem main06_plane_range_and_orders (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (distinct : middle ≠ last) (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (triv : ∀ σ : Gal K, ∀ x : killedBy A.Points p 1, σ • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    {T : Type*} [TopologicalSpace T] (ρ : Gal K → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ σ x, g ((LayerCoordinates.representation (Gal K) E σ).val.transpose.mulVec x) = D (ρ σ) (g x))
    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ a ∈ closure (ρ '' (Subgroup.derivedSeries (Gal K) h : Set (Gal K))),
        ∀ x, ∃ e, D a x - x - blockLie Z x = p^((r*2^h)/n+3) • e)
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (Gal K) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (ρ σ) x - x - blockLie Z x = p^((r*2^h)/n+3) • e) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (t : GroundMap B A)
      (F : LayerCoordinates p (Fin (2*n)) B.Points),
      (∀ x, t.pts (f.pts x) = p • x) ∧ (∀ y, f.pts (t.pts y) = p • y) ∧
      (∀ v, (∃ x, g (tatePull E F f.pts x) = v) ↔
        residueReduction p n v ∈ (planeMap first last middle).range) ∧
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  have rem (h : ℕ) := (orbit bits period hq odd hu hun hr frac h).1
  obtain ⟨B,f,t,F,d,fin,card,sur,tf,ft,other,range⟩ :=
    plane_lattice_isogeny analytic quotients A dim first last middle distinct E g triv away
  have top : g.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr g.surjective
  have readback (v) : (∃ x, g (tatePull E F f.pts x) = v) ↔
      residueReduction p n v ∈ (planeMap first last middle).range := by
    change v ∈ (g.toAddMonoidHom.comp (tatePull E F f.pts)).range ↔ _
    rw [range] <;> rfl
  refine ⟨B,f,t,F,tf,ft,readback,d,fin,card,sur,word_fields_from_lattices analytic bits period hq cop hu hun hr frac
    large first last middle hf hl hm B A other away F E _ _ range top
    (fun h => weightSL (p : ℤ_[p]) n (r*2^h)) (fun _ => rfl) ?_ ?_⟩
  · intro h x
    rw [← leading_block_index F (g.toAddMonoidHom.comp (tatePull E F f.pts)) ρ D cont
      (by intro σ v; simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
        dual_natural E F f.pts σ (f.equivariant σ),act]) h _ range _ hn (rem h) (plane_contains_p first last middle) (outside h) (inside h)]
    exact quotient_difference_criterion E F f.pts t.pts ft f.equivariant g (fun σ => D (ρ σ)) act _ range h x
  · intro h x
    rw [← leading_block_index E g.toAddMonoidHom ρ D cont act h _ top _ hn (rem h) (fun _ => AddSubgroup.mem_top _) (outside h) (inside h),← top]
    exact difference_criterion E g.toAddMonoidHom g.injective (fun σ => D (ρ σ)) act h x

end Q473Plus

