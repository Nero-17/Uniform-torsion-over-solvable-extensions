import Q473Plus.Cad.ArithmeticModelCharts

open Set
namespace Q473Plus.Cad

theorem principal_of_model_restriction {K B R k C X J T : Type}
    [Field K] [CommRing B] [CommRing T] [Algebra B T] [Algebra K T] [CommRing R] [Field k] [Algebra K k] [TopologicalSpace C] [Fintype J]
    (pt : X → C) (Z U : Set C) (base : ↥(pt ⁻¹' (Z ∩ U)) → R →+* k)
    (ev : C → B →+* k) (ι : B → R) (zero : ι 0 = 0)
    (fibres : ∀ x : ↥(pt ⁻¹' (Z ∩ U)), ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (y : A →ₐ[K] k) (ψ : T →ₐ[K] A),
      (∀ a, y (ψ (algebraMap B T a)) = base x (ι a)) ∧
      (∀ a, y (ψ (algebraMap B T a)) = ev (pt x.val) a))
    (down : ∀ b : B, b ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ _h : pt x ∈ Z ∩ U, ev (pt x) b ≠ 0)
    (j : J) (action : J → R ≃+* R) (unit : ∀ r, action j r = r)
    [IsDomain R] (descend : ∀ r : R, ∃ b, ι b = ∏ i, action i r) :
    ∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ h : pt x ∈ Z ∩ U, base ⟨x,h⟩ r ≠ 0 := by
  classical
  intro r hr
  obtain ⟨b,hb⟩ := descend r
  have nz : b ≠ 0 := by
    intro h
    have hn : (∏ i, action i r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => fun h => hr ((action i).injective (h.trans (map_zero (action i)).symm))
    exact hn (hb.symm.trans (by rw [h,zero]))
  obtain ⟨V,op,ne,good⟩ := down b nz
  refine ⟨V,op,ne,?_⟩
  intro x hx
  obtain ⟨h,hn⟩ := good x hx
  refine ⟨h,?_⟩
  obtain ⟨A,ring,alg,y,ψ,pull,restr⟩ := fibres ⟨x,h⟩
  have nonzero : base ⟨x,h⟩ (ι b) ≠ 0 := by
    rw [← pull,restr]
    exact hn
  rw [hb,map_prod] at nonzero
  have factor := Finset.prod_ne_zero_iff.mp nonzero j (Finset.mem_univ j)
  rw [unit] at factor
  exact factor

end Q473Plus.Cad
