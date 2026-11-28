/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.R418.Equal
public import AhlbergHoffman.R418.Coal
public import AhlbergHoffman.R418.Back

/-!
# The sector theorem: all targets in a fixed sector

`Sector.sector`: for each fixed supporting `ρ` there is an environment-measurable covariant
coalescing family of rays `G` such that almost surely `Sector.IsSectorFamily μ ρ ω (G ω)` holds:

* (a) `G x` is the only ray from `x` directed in `S_ρ`, at every root, and all `G x` coalesce;
* (b) for every target sequence directed in `S_ρ` (possibly depending on the environment) and every
  choice of geodesic walks from `x` to the targets, the walks converge locally to `G x`;
* (c) the common Busemann function satisfies `B(0, z) = ρ(z) + o(|z|)` uniformly;
* (d) every vertex has finitely many ancestors, and no bigeodesic has an end directed in `S_ρ`.

Proof: the coalescence proposition (`R418.Coal`) gives the extreme families `G⁻, G⁺` in a frame whose
half-plane contains `S_ρ`, the `rayb` lemma their deterministic supporting slopes, which equal `ρ` by
the unique support at an accumulation direction (`Sector.eq_of_isDirectedIn`); the `equal` lemma
identifies the extremes, and every directed ray lies between them (the `trap` lemma). Part (b) is
compactness with part (a) of the `trap` lemma. Part (d) is the finite-ancestry lemma (`R418.Back`) for
the successor graph of `G`, in the coordinates of the frame; its hypotheses are checked here.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Sector

open Trap

variable {P : Measure Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ}

/-- The conclusions (a)–(d) of Theorem `sector` for one configuration `ω` and one family of rays
`G`. -/
structure IsSectorFamily (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (ω : Config)
    (G : ℤ × ℤ → ℕ → ℤ × ℤ) : Prop where
  /-- (a) `G x` is a ray from `x` directed in `S_ρ`, -/
  mem : ∀ x, G x ∈ directedRays ω (contactArc μ ρ) x
  /-- (a) and the only one, -/
  unique : ∀ x, ∀ h ∈ directedRays ω (contactArc μ ρ) x, h = G x
  /-- (a) and all of them coalesce. -/
  coalesce : ∀ x y, Coalesce (G x) (G y)
  /-- (b) Geodesics to targets directed in `S_ρ` converge locally to `G x`. -/
  tendsto : ∀ x (z : ℕ → ℤ × ℤ), IsDirectedIn (contactArc μ ρ) z →
    ∀ p : ∀ n, grid.Walk x (z n), (∀ n, IsGeodesic ω (p n)) →
      ∀ k, ∀ᶠ n in atTop, ∀ i ≤ k, (p n).getVert i = G x i
  /-- (c) The Busemann function of every `G x` is asymptotically linear to `ρ`. -/
  busemann : ∀ x, BusemannLinearTo ω (G x) ρ
  /-- (d) Every ancestor set is finite, -/
  finite_anc : ∀ v, {z | ∃ n, G z n = v}.Finite
  /-- (d) and no bigeodesic has an end directed in `S_ρ`. -/
  no_bigeodesic : ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g →
    ¬ IsDirectedIn (contactArc μ ρ) (fun n : ℕ => g n) ∧
      ¬ IsDirectedIn (contactArc μ ρ) (fun n : ℕ => g (-n))

/-- Consistency: the suffix of `G x` from any of its vertices is the ray of that vertex. -/
theorem suffix_eq {ω : Config} {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hmem : ∀ x, G x ∈ directedRays ω (contactArc μ ρ) x)
    (huniq : ∀ x, ∀ h ∈ directedRays ω (contactArc μ ρ) x, h = G x) (x : ℤ × ℤ) (n : ℕ) :
    G (G x n) = fun k => G x (n + k) :=
  (huniq _ _ (mem_directedRays_suffix (hmem x) n)).symm

/-- **The sector theorem.** -/
theorem sector [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) :
    ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCoalescingRayFamily P envAct id G ∧
      ∀ᵐ ω ∂P, IsSectorFamily μ ρ ω (G ω) := by
  classical
  have hE := isStationaryExtension_self_of_assumptionA1 hP
  obtain ⟨F, hF, Gm, Gp, hGm, hGp, hae⟩ := Coal.coal hP hμ hsmooth hρ
  obtain ⟨B⟩ := Barriers.nonempty hsmooth hρ hF
  have hreg := ae_regular hP hμ hsmooth B
  obtain ⟨σm, _, bm, _, hbmae⟩ := rayb_common_cocycle hP hμ hGm
  obtain ⟨σp, _, bp, _, hbpae⟩ := rayb_common_cocycle hP hμ hGp
  -- the slopes of the two extremes are `ρ`
  have hσ : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {σ : Plane →L[ℝ] ℝ}
      {b : Config → ℤ × ℤ → ℤ × ℤ → ℝ},
      (∀ᵐ ω ∂P, G ω 0 ∈ directedRays ω (contactArc μ ρ) 0) →
      (∀ᵐ ω ∂P, (∀ x, IsBusemann ω (G ω x) (b ω)) ∧ AsympLinearTo (b ω 0) σ) → σ = ρ := by
    intro G σ b h1 h2
    obtain ⟨ω, hω1, hω2, hω3, hω4⟩ := (h1.and (h2.and (hμ.and (ae_unique hP)))).exists
    exact eq_of_isDirectedIn hsmooth hω4.1 hω3 hρ hω1.1.2 hω1.2 ⟨b ω, hω2.1 0, hω2.2⟩
  have hσm : σm = ρ := hσ (hae.mono fun ω h => (h 0).1) hbmae
  have hσp : σp = ρ := hσ (hae.mono fun ω h => (h 0).2.1) hbpae
  -- Lemma `equal` identifies the extremes
  have heq := Equal.equal hP hμ F hGm hGp (ρ := ρ)
    (by filter_upwards [hbmae] with ω h; exact ⟨bm ω, h.1 0, hσm ▸ h.2⟩)
    (by filter_upwards [hbpae] with ω h; exact ⟨bp ω, h.1 0, hσp ▸ h.2⟩)
    (by
      filter_upwards [hae, hreg] with ω h hr x
      exact ⟨tendsto_fst_of_mem hr (h x).1, tendsto_fst_of_mem hr (h x).2.1⟩)
  -- (a)
  have hA : ∀ᵐ ω ∂P, (∀ x, Gm ω x ∈ directedRays ω (contactArc μ ρ) x) ∧
      ∀ x, ∀ h ∈ directedRays ω (contactArc μ ρ) x, h = Gm ω x := by
    filter_upwards [hae, heq] with ω h he
    refine ⟨fun x => (h x).1, fun x g hg => ?_⟩
    obtain ⟨h1, h2⟩ := (h x).2.2 g hg
    rcases h1 with h1 | h1
    · exact h1
    rcases h2 with h2 | h2
    · rw [h2, he x]
    · exact absurd (below_trans h1 h2) (by rw [he x]; exact below_irrefl _)
  -- (d), finite ancestry: Lemma `back` for the successor graph in the coordinates of `F`
  set τ' : ℤ × ℤ → Config → Config := fun z => envAct (F.R.symm z)
  set succ : Config → ℤ × ℤ → ℤ × ℤ := fun ω y => F.R (Gm ω (F.R.symm y) 1)
  have hiter : ∀ᵐ ω ∂P, ∀ x n, (succ ω)^[n] (F.R x) = F.R (Gm ω x n) := by
    filter_upwards [hA] with ω h x n
    induction n with
    | zero => simp [succ, ((h.1 x).1.1 : Gm ω x 0 = x)]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [succ, AddEquiv.symm_apply_apply]
      rw [suffix_eq h.1 h.2 x n]
  have hanc := Back.ae_forall_finite_anc (P := P) (τ := τ') (succ := succ)
    (fun z => hE.measurePreserving_act _)
    (fun y => (Measurable.of_discrete (f := ⇑F.R)).comp (hGm.measurable _ 1))
    (fun ω z y => by
      simp only [succ, τ', hGm.covariant, map_sub, AddEquiv.apply_symm_apply, map_add])
    (by
      filter_upwards [hiter, hGm.ae_coalesce] with ω hit hc y y'
      obtain ⟨a, b, hab⟩ := hc (F.R.symm y) (F.R.symm y')
      refine ⟨a, b, ?_⟩
      have e1 := hit (F.R.symm y) a
      have e2 := hit (F.R.symm y') b
      rw [AddEquiv.apply_symm_apply] at e1 e2
      rw [e1, e2]
      exact congrArg F.R (by simpa using hab 0))
    (by
      filter_upwards [hiter, hA, hreg] with ω hit h hr y
      have := hit (F.R.symm y)
      simp only [AddEquiv.apply_symm_apply] at this
      simp only [this]
      exact tendsto_fst_of_mem hr (h.1 _))
  refine ⟨Gm, hGm, ?_⟩
  filter_upwards [hA, hreg, hGm.ae_coalesce, hbmae, hiter, hanc, ae_unique hP] with ω h hr hc
    hb hit hfin hu
  have hfinanc : ∀ v, {z | ∃ n, Gm ω z n = v}.Finite := by
    intro v
    refine ((hfin (F.R v)).preimage F.injective.injOn).subset fun z ⟨n, hn⟩ => ⟨n, ?_⟩
    rw [hit z n, hn]
  refine ⟨h.1, h.2, hc, ?_, fun x => ⟨bm ω, hb.1 x, hσm ▸ hb.2⟩, hfinanc, ?_⟩
  · -- (b): compactness and Lemma `trap`(a)
    intro x z hz p hp k
    have ht := (isCompact_pathBox x).tendsto_nhds_of_unique_mapClusterPt (l := atTop)
      (f := fun n => (p n).getVert) (y := Gm ω x)
      (Eventually.of_forall fun n => getVert_mem_pathBox (p n)) fun g _ hcl =>
        h.2 x g (mem_directedRays_of_mapClusterPt hr p hp hz.1
          (fun δ hδ => eventually_cone_of_isDirectedIn B hz hδ) hcl)
    exact (ht.eventually_mem (agree_mem_nhds (Gm ω x) k)).mono fun n hn i hi => hn i hi
  · -- (d): no bigeodesic has a directed end
    have key : ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g →
        ¬ IsDirectedIn (contactArc μ ρ) (fun n : ℕ => g n) := by
      intro g hg hd
      have hm : ∀ m : ℕ, Gm ω (g (-(m : ℤ))) m = g 0 := by
        intro m
        have hray : (fun k : ℕ => g (-(m : ℤ) + k)) ∈
            directedRays ω (contactArc μ ρ) (g (-(m : ℤ))) := by
          refine ⟨⟨by simp, hg (-(m : ℤ))⟩, ?_⟩
          rw [← isDirectedIn_shift_iff _ m]
          convert hd using 2 with k
          push_cast; ring_nf
        rw [← h.2 _ _ hray]
        simp
      have hinj : Function.Injective fun m : ℕ => g (-(m : ℤ)) := fun a b hab => by
        have := (Glue.isLine_planar hu.1 hg).injective hab
        omega
      exact Set.infinite_of_injective_forall_mem (s := {z | ∃ n, Gm ω z n = g 0}) hinj
        (fun m => ⟨m, hm m⟩) (hfinanc (g 0))
    intro g hg
    exact ⟨key g hg, key _ (isBigeodesic_neg hg)⟩

end AhlbergHoffman.R418.Sector
