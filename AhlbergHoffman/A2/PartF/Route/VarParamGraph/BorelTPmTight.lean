/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Basic
public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Edge
public import AhlbergHoffman.A2.Core.Metric

/-!
# Tight rays at marked node parameters

Approximate a node by family values and take
prefix limits of calibrated rays. All coordinates are continuous on the nodes
by the specification, so the Lipschitz and endpoint inputs are unnecessary.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- A Busemann cocycle of any ray admits a tight ray from every root. -/
theorem exists_tightRaysFrom_rayCocycle {ω : Config} (hω : IsMetricConfig ω)
    {g : Ray} (hg : g ∈ rays ω (g 0)) (x : Vertex) :
    (tightRaysFrom ω (rayCocycle ω g hg) x).Nonempty := by
  obtain ⟨k, hk⟩ := PartB.CornerAux.exists_geodesicPrefixLimit hω hg (x := x)
  have hr := PartB.Transfer.mem_rays_of_prefixLimit hk
  refine ⟨k, hr.1, ?_, ?_⟩
  · rwa [hr.1]
  · exact busemann_tight_of_prefixLimit (isBusemann_rayCocycle hg) hk

/-- Existence of calibrated rays passes to limits of cocycle coordinates. -/
theorem exists_tightRaysFrom_of_tendsto {ω : Config} {B : ℕ → Cocycle} {b : Cocycle}
    (x : Vertex) (hex : ∀ n, (tightRaysFrom ω (B n) x).Nonempty)
    (hlim : ∀ a c, Tendsto (fun n => B n a c) atTop (𝓝 (b a c))) :
    (tightRaysFrom ω b x).Nonempty := by
  choose g hg using hex
  have hr (n : ℕ) : g n ∈ rays ω x := by
    have h := (hg n).2.1
    rwa [(hg n).1] at h
  obtain ⟨k, hk, q, hq, hconv⟩ := exists_tendsto_subseq_rays ω g hr
  refine ⟨k, hk.1, ?_, ?_⟩
  · rwa [hk.1]
  · intro m
    have hev : ∀ᶠ n in atTop, B (q n) (k m) (k (m + 1)) =
        (passageTime ω (k m) (k (m + 1)) : ℝ) := by
      filter_upwards [eventually_agreeUpTo_of_tendsto hconv (m + 1)] with n hn
      change AgreeUpTo (g (q n)) k (m + 1) at hn
      have he := (hg (q n)).2.2 m
      rwa [hn m (by omega), hn (m + 1) le_rfl] at he
    exact tendsto_nhds_unique ((hlim _ _).comp hq.tendsto_atTop)
      (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm))

end VarParamGraphAux

theorem Route.F745 (hF708 : Stmt.F708) : Stmt.F745 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF708 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hD.at_family, hD.continuous_on_nodes, ae_isMetricConfig P hP] with ω hlen hat hcont hmet
  intro ρ hρ u hu x
  obtain ⟨s, hs, hsu⟩ := mem_closure_iff_seq_limit.mp hu
  have hsn (n : ℕ) : s n ∈ varNodes C J O ω ρ := subset_closure (hs n)
  have hex (n : ℕ) : (tightRaysFrom ω (D.b ω ρ (s n)) x).Nonempty := by
    obtain ⟨_, g, hg, hv⟩ := hs n
    rw [hat ρ hρ g hg (s n) ((hlen ρ hρ).2.1 (hsn n)) hv]
    exact VarParamGraphAux.exists_tightRaysFrom_rayCocycle hmet hg.1 x
  apply VarParamGraphAux.exists_tightRaysFrom_of_tendsto x hex
  intro a c
  exact (hcont ρ hρ a c u hu).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hsu, Eventually.of_forall hsn⟩)

end AhlbergHoffman.A2.PartF
