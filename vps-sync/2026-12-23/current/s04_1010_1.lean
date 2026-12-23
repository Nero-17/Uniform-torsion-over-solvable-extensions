import Mathlib
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology Order
open scoped ENat
namespace Q473.CE74.Open1010
universe u

/-- A chain in a closed proper subspace extends by the irreducible ambient space.
This also covers the empty subspace, which has no nonempty chain. -/
theorem drop {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    (C : Set T) (hc : IsClosed C) (hp : C ≠ univ)
    (r : ℕ) (hr : topologicalKrullDim T = r) :
    topologicalKrullDim C < r := by
  classical
  unfold topologicalKrullDim at hr ⊢
  rw [krullDim_lt_coe_iff]
  intro l
  let j : C → T := Subtype.val
  have hj : IsInducing j := IsInducing.subtypeVal
  let L := l.map _ (IrreducibleCloseds.map_strictMono_of_isInducing hj)
  let A : IrreducibleCloseds T :=
    { carrier := univ, isClosed' := isClosed_univ, isIrreducible' := IrreducibleSpace.isIrreducible_univ T }
  have hsub : (L.last : Set T) ⊆ C := by
    change closure (j '' (l.last : Set C)) ⊆ C
    exact closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact x.property) hc
  have hlt : L.last < A := by
    refine lt_of_le_not_ge (show L.last ≤ A from Set.subset_univ (L.last : Set T)) ?_
    intro h
    exact hp (Set.eq_univ_of_univ_subset (Set.Subset.trans (show univ ⊆ (L.last : Set T) from h) hsub))
  let L' : LTSeries (IrreducibleCloseds T) := L.snoc A hlt
  have hle : (L'.length : WithBot ℕ∞) ≤ krullDim (IrreducibleCloseds T) :=
    le_sSup ⟨L', rfl⟩
  rw [hr] at hle
  have hn : L'.length ≤ r := by exact_mod_cast hle
  exact show l.length + 1 ≤ r from hn

variable (X : ℕ → Scheme.{u}) (p : ∀ i, X (i+1) ⟶ X i)

private theorem outside {T : Type*} {Z : Set T} (h : Z ≠ univ) : Zᶜ.Nonempty := by
  by_contra hn
  exact h (Set.eq_univ_of_forall (fun x => by
    by_contra hx
    exact hn ⟨x, hx⟩))

theorem descend (n r : ℕ) (Zn : Set (X n)) (hc : IsClosed Zn) (hp : Zn ≠ univ)
    (smooth : ∀ i < n, Smooth (p i))
    (irr : ∀ i < n, ∀ y : X i, IrreducibleSpace ((p i).fiber y))
    (dim : ∀ i < n, ∀ y : X i, topologicalKrullDim ((p i).fiber y) = r) :
    ∃ Z : ∀ i, Set (X i), Z n = Zn ∧
      (∀ i ≤ n, IsClosed (Z i) ∧ (Z i)ᶜ.Nonempty) ∧
      ∀ i < n, (Z i)ᶜ = (p i) '' (Z (i+1))ᶜ ∧ IsOpen (Z i)ᶜ ∧
        ∀ y ∈ (Z i)ᶜ,
          let B := (p i).fiberι y ⁻¹' Z (i+1)
          IsClosed B ∧ B ≠ univ ∧ topologicalKrullDim B < r := by
  classical
  induction n with
  | zero =>
    refine ⟨fun i => if h : i = 0 then h.symm ▸ Zn else ∅, by simp, ?_, by simp⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simpa using And.intro hc (outside hp)
  | succ n ih =>
    let O := p n '' Znᶜ
    letI : Smooth (p n) := smooth n (by omega)
    have ho : IsOpen O := (p n).isOpenMap _ hc.isOpen_compl
    have hne : O.Nonempty := (outside hp).image _
    have hproper : Oᶜ ≠ univ := by
      obtain ⟨y, hy⟩ := hne
      intro e
      exact (show y ∈ Oᶜ from by rw [e]; exact Set.mem_univ _) hy
    obtain ⟨Z, hz, good, step⟩ := ih Oᶜ ho.isClosed_compl hproper
      (fun i hi => smooth i (by omega)) (fun i hi => irr i (by omega))
      (fun i hi => dim i (by omega))
    let W : ∀ i, Set (X i) := fun i => if h : i = n+1 then h.symm ▸ Zn else Z i
    have old (i : ℕ) (hi : i ≤ n) : W i = Z i := dif_neg (by omega)
    have last : W (n+1) = Zn := by simp [W]
    refine ⟨W, last, ?_, ?_⟩
    · intro i hi
      by_cases e : i = n+1
      · subst i
        rw [last]
        exact ⟨hc, outside hp⟩
      rw [old i (by omega)]
      exact good i (by omega)
    intro i hi
    by_cases e : i = n
    · subst i
      rw [old n le_rfl, hz, compl_compl, last]
      refine ⟨rfl, ho, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      letI := irr n (by omega) (p n x)
      have hb := hc.preimage ((p n).fiberι (p n x)).continuous
      have hproper' : (p n).fiberι (p n x) ⁻¹' Zn ≠ univ := by
        intro eq
        have mem : (p n).asFiber x ∈ (p n).fiberι (p n x) ⁻¹' Zn := by rw [eq]; trivial
        exact hx (by simpa only [Set.mem_preimage, Scheme.Hom.fiberι_asFiber] using mem)
      exact ⟨hb, hproper', drop _ hb hproper' r (dim n (by omega) _)⟩
    rw [old i (by omega), old (i+1) (by omega)]
    exact step i (by omega)

end Q473.CE74.Open1010
#print axioms Q473.CE74.Open1010.descend
#print axioms Q473.CE74.Open1010.drop
