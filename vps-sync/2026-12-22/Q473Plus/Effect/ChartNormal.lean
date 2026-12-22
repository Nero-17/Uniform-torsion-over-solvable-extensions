import Q473Plus.Effect.HilbertChartFirst
namespace Q473Plus.Effect.Atlas.Query
open Module
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {q : ℕ}

def chartNormal (code : (Fin q → I) → ℕ) (D : Submodule K (I → K))
    (v : I → I → K) : Prop :=
  ∃ (pick : Fin q → I) (a : I → Fin q → K),
    LinearIndependent K (fun j => D.mkQ (Pi.single (pick j) 1)) ∧
    (∀ u : Fin q → I, LinearIndependent K (fun j => D.mkQ (Pi.single (u j) 1)) →
      code pick ≤ code u) ∧
    (∀ i, ∑ j, a i j • D.mkQ (Pi.single (pick j) 1) = D.mkQ (Pi.single i 1)) ∧
    ∀ i, v i = ∑ j, a i j • Pi.single (pick j) 1

theorem chart_normal_exists (code : (Fin q → I) → ℕ) (inj : Function.Injective code)
    (D : Submodule K (I → K)) (dim : finrank K ((I → K) ⧸ D) = q) :
    ∃ v, chartNormal code D v := by
  obtain ⟨pick,B,a,_,hb,ha,_,least,_⟩ :=
    hilbert_chart_first D.mkQ D.mkQ_surjective dim code inj
  refine ⟨fun i => ∑ j, a i j • Pi.single (pick j) 1,pick,a,?_,least,?_,fun _ => rfl⟩
  · rw [← show ⇑B = fun j => D.mkQ (Pi.single (pick j) 1) from funext hb]
    exact B.linearIndependent
  · intro i
    simpa only [hb] using ha i

theorem chart_normal_unique (code : (Fin q → I) → ℕ) (inj : Function.Injective code)
    (D : Submodule K (I → K)) (u v : I → I → K)
    (hu : chartNormal code D u) (hv : chartNormal code D v) : u = v := by
  obtain ⟨p,a,ip,lp,ha,eu⟩ := hu
  obtain ⟨q,b,iq,lq,hb,ev⟩ := hv
  have eq := inj (le_antisymm (lp q iq) (lq p ip))
  subst q
  have ab : a = b := by
    funext i j
    apply sub_eq_zero.mp
    apply Fintype.linearIndependent_iff.mp ip (fun k => a i k - b i k) _ j
    simp only [sub_smul,Finset.sum_sub_distrib,ha,hb,sub_self]
  subst b
  exact funext fun i => (eu i).trans (ev i).symm
end Q473Plus.Effect.Atlas.Query

