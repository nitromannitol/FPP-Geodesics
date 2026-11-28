/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.Infra.Analytic

/-!
# Measurability of the extremes

`tendsto_barrier_upper`: on the regular event, **any** rays `cₘ` from `x` directed in the barrier
sectors `S_{upₘ}` approaching `S_ρ` from above converge to the upper extreme `G⁺(x)`. Indeed far
vertices of `cₘ` are targets directed in `S_ρ` and lying between `G⁺(x)` and a fixed upper exterior
barrier, so part (d) of the `trap` lemma applies to the prefixes of `cₘ`.

Consequently `G⁺(x)ₙ = v` exactly when *some* sequence of barrier rays `cₘ` has `cₘ(n) = v`
eventually: an analytic projection of a Borel set of environments and sequences of paths. Hence
`ω ↦ G⁺(ω, x)ₙ` is measurable for the completed environment field (`aemeasurable_upper`). This
replaces a countable dense collection and running maxima by one projection; no measurable choice is
needed.

`ae_regular`: the regular event has probability one.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Trap

variable {ω : Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {P : Measure Config}

/-- **Barrier rays converge to the upper extreme.** -/
theorem tendsto_barrier_upper {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ}
    {c : ℕ → ℕ → ℤ × ℤ} (hc : ∀ m, c m ∈ directedRays ω (contactArc μ (B.up m)) x) (k : ℕ) :
    ∀ᶠ m in atTop, Agree k (c m) (upper F μ ρ ω x) := by
  set g := upper F μ ρ ω x with hgdef
  have hg := isTop_upper hreg x
  rw [← hgdef] at hg
  set lo := F.slope B.ulo
  set hi := F.slope B.uhi
  have hlohi : lo ≤ hi := B.slope_ulo_le_uhi
  -- the fixed upper exterior barrier
  have hgc : Below F g (c 0) := below_of_up hreg (hc 0) hg.1
  have hgs := tendsto_fst_of_mem hreg hg.1
  -- index from which the sectors lie strictly between `S_ρ` and the fixed barrier
  have hm₁ := B.up_close (B.upA 0 - hi) (by linarith [B.up_gt 0])
  -- choice of far vertices
  have hN : ∀ m, ∃ N, m ≤ N ∧ F.R (c m N) ∈ Planar.slopeCone (B.upA m) (B.upB m) ∧
      (m : ℤ) ≤ (F.R (c m N)).1 ∧
      (B.upB m < B.upA 0 → Planar.IsRightOf (line F g (c 0)) (F.R (c m N))) := by
    intro m
    have hcone := eventually_cone_up B m (hc m).2
    have hesc := tendsto_cofinite_of_mem_rays hreg.pos (hc m).1
    by_cases hlt : B.upB m < B.upA 0
    · set δm := (B.upA m - hi) / 2
      have hδm : 0 < δm := half_pos (by linarith [B.up_gt m])
      have hAB := B.upA_lt_upB m
      obtain ⟨⟨R₀, hR₀⟩, -, -⟩ := barrier_sides (F := F) hreg.pos hreg.unique hg.1.1 (hc 0).1
        (θ₁ := lo - δm) (θ₂ := hi + δm) (θ₃ := B.upA 0) (θ₄ := B.upB 0)
        (by simp only [δm]; linarith [B.up_gt m]) (eventually_cone_of_isDirectedIn B hg.1.2 hδm)
        (eventually_cone_up B 0 (hc 0).2)
      obtain ⟨N, hNm, hNc, hNf⟩ := ((eventually_ge_atTop m).and (hcone.and
        (eventually_fst_ge (tendsto_R_cofinite (F := F) hesc) hcone (max R₀ m)))).exists
      refine ⟨N, hNm, hNc, le_of_max_le_right hNf, fun _ => hR₀ _ (le_of_max_le_left hNf) ?_ ?_⟩
      · obtain ⟨h0, h1, -⟩ := hNc
        have h0' : (0 : ℝ) < (F.R (c m N)).1 := by exact_mod_cast h0
        have : hi + δm < B.upA m := by simp only [δm]; linarith [B.up_gt m]
        nlinarith
      · obtain ⟨h0, -, h2⟩ := hNc
        have h0' : (0 : ℝ) < (F.R (c m N)).1 := by exact_mod_cast h0
        nlinarith
    · obtain ⟨N, hNm, hNc, hNf⟩ := ((eventually_ge_atTop m).and (hcone.and
        (eventually_fst_ge (tendsto_R_cofinite (F := F) hesc) hcone m))).exists
      exact ⟨N, hNm, hNc, hNf, fun h => absurd h hlt⟩
  choose N hNm hNc hNf hNr using hN
  -- the prefixes of the barrier rays as geodesic walks
  have hw := fun m => exists_walk_of_ray (hc m).1 (N m)
  choose p hp hpl hpc using hw
  have hz : Tendsto (fun m => c m (N m)) atTop cofinite := by
    intro T hT
    have hfin : (F.R '' Tᶜ).Finite := (show Tᶜ.Finite from hT).image _
    obtain ⟨M₀, hM₀⟩ := hfin.bddAbove
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt M₀.1
    refine Filter.mem_map.2 ?_
    filter_upwards [eventually_ge_atTop M₁] with m hm
    by_contra hmT
    have h1 := (hM₀ ⟨_, hmT, rfl⟩ : F.R (c m (N m)) ≤ M₀).1
    have h3 : (M₁ : ℤ) ≤ m := by exact_mod_cast hm
    have h2 := hNf m
    omega
  have hzc : ∀ δ > 0, ∀ᶠ m in atTop,
      F.R (c m (N m)) ∈ Planar.slopeCone (F.slope B.ulo - δ) (F.slope B.uhi + δ) := by
    intro δ hδ
    filter_upwards [B.up_close δ hδ] with m hm
    exact slopeCone_mono (by linarith [B.up_gt m]) hm.le (hNc m)
  have hright : ∀ᶠ m in atTop, Planar.IsRightOf (line F g (c 0)) (F.R (c m (N m))) := by
    filter_upwards [hm₁] with m hm
    exact hNr m (by linarith)
  filter_upwards [tendsto_of_isTop hreg hg (hc 0) p hp hz hzc hright k, eventually_ge_atTop k]
    with m h1 hmk i hi
  rw [← hpc m i (hi.trans (hmk.trans (hNm m)))]
  exact h1 i hi

/-! ### The regular event -/

theorem ae_unique [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p := by
  obtain ⟨F₀, hFprob, hIID, hF0, -⟩ := hP
  have hlt := Bridge.singleton_lt_bondCriticalProb_of_forall_eq_zero F₀ hF0
  filter_upwards [R418.ae_forall_pos F₀ hF0 P hIID, Bridge.ae_exists_isPath_isGeodesic F₀ hlt P hIID,
    R418.ae_forall_walkCost_ne F₀ hF0 P hIID] with ω hpos hex hne
  refine ⟨hpos, fun u v => ?_⟩
  obtain ⟨γ, hγ, hgγ⟩ := hex u v
  refine ⟨γ, hgγ, fun p hp => ?_⟩
  by_contra hpγ
  have hpp := Glue.isPath_of_isGeodesic hpos hp
  exact hne u v p γ hpp hγ hpγ (hp.trans hgγ.symm)

/-- **The regular event has probability one.** -/
theorem ae_regular [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (B : Barriers μ ρ F) :
    ∀ᵐ ω ∂P, Regular B ω := by
  filter_upwards [ae_unique hP, Exist.ae_directedRays_nonempty hP hμ hsmooth B.supp,
    ae_all_iff.2 fun n => Exist.ae_directedRays_nonempty hP hμ hsmooth (B.up_supp n),
    ae_all_iff.2 fun n => Exist.ae_directedRays_nonempty hP hμ hsmooth (B.dn_supp n)]
    with ω h1 h2 h3 h4
  exact ⟨h1.1, h1.2, fun n => h3 n, fun n => h4 n, h2⟩

/-! ### Measurability -/

/-- The Borel set of environments with a sequence of barrier rays from `x` whose `n`-th vertices
are eventually `v` (the sequence `m ↦ cₘ` is coded as a function on `ℕ × ℕ`). -/
theorem measurableSet_barrierSeq (B : Barriers μ ρ F) (x : ℤ × ℤ) (n : ℕ) (v : ℤ × ℤ) :
    MeasurableSet {p : Config × (ℕ × ℕ → ℤ × ℤ) |
      (∀ m, (fun i => p.2 (m, i)) ∈ directedRays p.1 (contactArc μ (B.up m)) x) ∧
        ∃ M, ∀ m, M ≤ m → p.2 (m, n) = v} := by
  have e : {p : Config × (ℕ × ℕ → ℤ × ℤ) |
      (∀ m, (fun i => p.2 (m, i)) ∈ directedRays p.1 (contactArc μ (B.up m)) x) ∧
        ∃ M, ∀ m, M ≤ m → p.2 (m, n) = v} =
      (⋂ m, (fun p : Config × (ℕ × ℕ → ℤ × ℤ) => (p.1, fun i => p.2 (m, i))) ⁻¹'
        {q : Config × (ℕ → ℤ × ℤ) | q.2 ∈ directedRays q.1 (contactArc μ (B.up m)) x}) ∩
        ⋃ M, ⋂ m, ⋂ (_ : M ≤ m), (fun p : Config × (ℕ × ℕ → ℤ × ℤ) => p.2 (m, n)) ⁻¹' {v} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_preimage,
      mem_singleton_iff]
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun m => ?_)
    (MeasurableSet.iUnion fun M => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_)
  · have hmap : Measurable fun p : Config × (ℕ × ℕ → ℤ × ℤ) => (p.1, fun i => p.2 (m, i)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply (m, i)).comp measurable_snd)
    exact hmap (Exist.measurableSet_directedRays (B.up_supp m) x)
  · exact ((measurable_pi_apply (m, n)).comp measurable_snd) (measurableSet_singleton v)

theorem upper_eq_iff {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) (n : ℕ)
    (v : ℤ × ℤ) : upper F μ ρ ω x n = v ↔ ω ∈ Prod.fst '' {p : Config × (ℕ × ℕ → ℤ × ℤ) |
      (∀ m, (fun i => p.2 (m, i)) ∈ directedRays p.1 (contactArc μ (B.up m)) x) ∧
        ∃ M, ∀ m, M ≤ m → p.2 (m, n) = v} := by
  constructor
  · intro h
    choose c hc using fun m => hreg.ray_up m x
    obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_barrier_upper hreg hc n)
    exact ⟨(ω, fun q => c q.1 q.2), ⟨hc, M, fun m hm => (hM m hm n le_rfl).trans h⟩, rfl⟩
  · rintro ⟨⟨ω', c⟩, ⟨hc, M, hM⟩, rfl⟩
    obtain ⟨m, hm1, hm2⟩ := ((tendsto_barrier_upper (c := fun m i => c (m, i)) hreg hc n).and
      (eventually_ge_atTop M)).exists
    exact (hm1 n le_rfl).symm.trans (hM m hm2)

theorem nullMeasurableSet_upper_eq [IsProbabilityMeasure P] {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) (x : ℤ × ℤ) (n : ℕ) (v : ℤ × ℤ) :
    NullMeasurableSet {ω | upper F μ ρ ω x n = v} P := by
  refine (nullMeasurableSet_image_fst (measurableSet_barrierSeq B x n v) P).congr ?_
  filter_upwards [hreg] with ω hω
  exact propext (upper_eq_iff hω x n v).symm

/-- **The upper extreme is measurable** in the completed environment field. -/
theorem aemeasurable_upper [IsProbabilityMeasure P] {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) (x : ℤ × ℤ) (n : ℕ) :
    AEMeasurable (fun ω => upper F μ ρ ω x n) P := by
  refine NullMeasurable.aemeasurable ?_
  exact measurable_to_countable' fun v => nullMeasurableSet_upper_eq hreg x n v

end AhlbergHoffman.R418.Trap
