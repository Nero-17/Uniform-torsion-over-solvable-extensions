import CadMemberGraph1113
namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

set_option maxHeartbeats 1200000 in
theorem member_projective_graph1113 {g d n a : ℕ} (i : Member g d)
    {A Ω : Type} [CommRing A] [Algebra ℚ A] [Field Ω]
    (emb : i.K →+* Ω) (q : MvPolynomial (Fin n) ℚ →ₐ[ℚ] A)
    (sur : Function.Surjective q) (v w : A →ₐ[ℚ] i.K)
    (collision : ∀ j, emb (v (q (MvPolynomial.X j))) = emb (w (q (MvPolynomial.X j))))
    {P Q V : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup V] [Module Ω V]
    (u : P ↪ Submodule Ω V) (t : Q ↪ Submodule Ω V)
    (lines : ∀ x, Module.finrank Ω ↥(u x) = 1)
    (T : V ≃ₗ[Ω] V)
    (image : Set.range (fun x => (u x).map T.toLinearMap) = Set.range t)
    (graph : ∀ x y : P, ∃ b c : Q, t b = (u x).map T.toLinearMap ∧
      t c = (u y).map T.toLinearMap ∧ t (b+c) = (u (x+y)).map T.toLinearMap)
    (marks : Fin (2*a) → P) (marks' : Fin (2*a) → Q)
    (ordered : ∀ j, t (marks' j) = (u (marks j)).map T.toLinearMap) :
    v = w ∧ evaluationResidue1113 v = evaluationResidue1113 w ∧
    ∃ e : P ≃+ Q, (∀ x, t (e x) = (u x).map T.toLinearMap) ∧ e 0 = 0 ∧
      (∀ j, e (marks j) = marks' j) ∧
      (∀ x y z : P, x + y = z ↔ e x + e y = e z) ∧
      ∀ x, Module.finrank Ω ↥(u x) = 1 := by
  classical
  have has (x : P) : ∃ b : Q, t b = (u x).map T.toLinearMap := by
    change (u x).map T.toLinearMap ∈ Set.range t
    rw [← image]
    exact ⟨x,rfl⟩
  choose f hf using has
  have inj : Function.Injective f := by
    intro x y h
    apply u.injective
    apply Submodule.map_injective_of_injective T.injective
    rw [← hf,← hf,h]
  have onto : Function.Surjective f := by
    intro b
    have hb : t b ∈ Set.range (fun x => (u x).map T.toLinearMap) := by
      rw [image]
      exact ⟨b,rfl⟩
    obtain ⟨x,hx⟩ := hb
    exact ⟨x,t.injective ((hf x).trans hx)⟩
  have add (x y z : P) (h : x+y = z) : f x + f y = f z := by
    subst z
    obtain ⟨b,c,hb,hc,hbc⟩ := graph x y
    rw [t.injective ((hf x).trans hb.symm),t.injective ((hf y).trans hc.symm)]
    exact t.injective (hbc.trans (hf _).symm)
  obtain ⟨eq,res,e,he,hzero,hm,hg⟩ := member_marked_graph1113 i emb q sur v w collision
    (Equiv.ofBijective f ⟨inj,onto⟩) marks marks' add
    (fun j => t.injective ((hf _).trans (ordered j).symm))
  exact ⟨eq,res,e,fun x => by rw [he]; exact hf x,hzero,hm,hg,lines⟩

end Q473Plus.Cad
