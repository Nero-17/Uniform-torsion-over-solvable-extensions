import IImageRetract
import IIdemReps

namespace Q473Plus.Cad

theorem finite_retract_images {R V W X : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module.Finite R W]
    (J : Ideal R) [Finite (R ⧸ J)] (hJ : J ≤ Ideal.jacobson ⊥)
    {G : X → Type*} [∀ x, Group (G x)]
    (ρ : ∀ x, G x →* (V ≃ₗ[R] V)) (τ : ∀ x, G x →* (W ≃ₗ[R] W))
    (i : X → V →ₗ[R] W) (r : X → W →ₗ[R] V)
    (hi : ∀ x v, r x (i x v) = v)
    (ha : ∀ x g v, i x (ρ x g v) = τ x g (i x v))
    (hb : ∀ x g w, r x (τ x g w) = ρ x g (r x w))
    (fin : (Set.range fun x => (τ x).range).Finite) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ e : V ≃ₗ[R] V,
      (fun t => e * t * e⁻¹) '' Set.range (ρ x) = Set.range (ρ y) := by
  classical
  letI := fin.fintype
  let T := Set.range fun x => (τ x).range
  let Xs := fun t : T => {x : X // (τ x).range = t.val}
  have sub (t : T) : ∃ s : Set (Xs t), s.Finite ∧ ∀ x : Xs t, ∃ y ∈ s,
      ∃ e : V ≃ₗ[R] V,
        (fun a => e * a * e⁻¹) '' Set.range (ρ x.val) = Set.range (ρ y.val) := by
    obtain ⟨s,hs,h⟩ := idem_reps J hJ t.val.subtype
      (fun x : Xs t => (i x.val).comp (r x.val))
      (by intro x w; simp only [LinearMap.comp_apply, hi])
      (by
        intro x a w
        have mem : a.val ∈ (τ x.val).range := by rw [x.property]; exact a.property
        obtain ⟨g,hg⟩ := mem
        change i x.val (r x.val (a.val w)) = a.val (i x.val (r x.val w))
        rw [← hg, hb, ha])
    refine ⟨s, hs, ?_⟩
    intro x
    obtain ⟨y,hy,u,hu,hc⟩ := h x
    refine ⟨y,hy,image_retract_conjugacy (ρ x.val) (ρ y.val)
      (τ x.val) (τ y.val) (i x.val) (i y.val) (r x.val) (r y.val)
      (hi _) (hi _) (ha _) (ha _) ?_ u hu ?_⟩
    · exact congrArg SetLike.coe (x.property.trans y.property.symm)
    · intro g w
      have mem : τ x.val g ∈ t.val :=
        (congrArg (fun P : Subgroup (W ≃ₗ[R] W) => τ x.val g ∈ P) x.property).mp ⟨g,rfl⟩
      exact hc ⟨_,mem⟩ w
  choose s hs using sub
  refine ⟨⋃ t : T, (fun x : Xs t => x.val) '' s t,
    Set.finite_iUnion (fun t => (hs t).1.image _), ?_⟩
  intro x
  let t : T := ⟨(τ x).range,x,rfl⟩
  obtain ⟨y,hy,e,he⟩ := (hs t).2 ⟨x,rfl⟩
  exact ⟨y.val,Set.mem_iUnion.mpr ⟨t,y,hy,rfl⟩,e,he⟩

end Q473Plus.Cad
