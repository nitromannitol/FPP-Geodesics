/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The midpoint problem

The event is `Deductions.MidEvent a b`: some geodesic walk from `a` to `b` visits `0`. It is
measurable (a countable union over walks through `0`).

* Sector case (`Deductions.midpoint_sector`): let the deterministic targets `v_k` be
  directed in a fixed `S_ρ` and `|u_k| → ∞`. On the event of the sector theorem for `ρ`, the midpoint
  event occurs only finitely often (`Deductions.eventually_notMem_midEvent`). Otherwise, for each
  `m`, the vertex `m` steps before `0` on the geodesics from `u_k` lies in the box of radius `m`,
  so one vertex `w` occurs infinitely often; the portions from `w` to `v_k` are geodesics to targets
  directed in `S_ρ`, which by all-target convergence (part (b) of the sector theorem) follow `G_ρ(w)` for
  `m` steps, so `G_ρ(w)` reaches `0` at generation `m`. The ancestors of `0` would then be
  infinite, against finite ancestry (part (d) of the sector theorem). Dominated convergence gives the decay.
  A local limit of the portions from `0` toward `u_k` is replaced by this
  generation-by-generation pigeonhole, which needs no diagonal extraction.
* General case (`Deductions.midpoint_problem`): every subsequence has a further
  subsequence along which `v_k / |v_k|` converges to a unit `u`; with `ρ_u` a support at `u`, the
  targets are directed in `S_{ρ_u}` and the sector case applies.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Deductions

variable {P : Measure Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {ω : Config}
  {G : ℤ × ℤ → ℕ → ℤ × ℤ}

/-- The midpoint event: some geodesic walk from `a` to `b` visits `0`. -/
def MidEvent (a b : ℤ × ℤ) : Set Config :=
  {ω | ∃ p : grid.Walk a b, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}

theorem measurableSet_midEvent (a b : ℤ × ℤ) : MeasurableSet (MidEvent a b) := by
  have e : MidEvent a b = ⋃ p : grid.Walk a b, ⋃ (_ : (0 : ℤ × ℤ) ∈ p.support),
      {ω | (walkCost ω p : ℝ) = passageTime ω a b} := by
    ext ω
    simp only [MidEvent, IsGeodesic, Set.mem_ofPred_eq, Set.mem_iUnion, NNReal.coe_inj,
      exists_prop]
    exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩, fun ⟨p, h2, h1⟩ => ⟨p, h1, h2⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun (Shape.measurable_walkCost p).coe_nnreal_real
      (Shape.measurable_passageTime_real a b)

/-- If the midpoint event occurs infinitely often, then for every `m` some vertex is an ancestor
of `0` at generation `m` in the family of Theorem `sector`. -/
theorem exists_anc_of_frequently (hs : Sector.IsSectorFamily μ ρ ω G) {u v : ℕ → ℤ × ℤ}
    (hu : Tendsto u atTop cofinite) (hv : IsDirectedIn (contactArc μ ρ) v)
    (hfreq : ∃ᶠ k in atTop, ω ∈ MidEvent (u k) (v k)) (m : ℕ) : ∃ w, G w m = 0 := by
  set Bm : Set (ℤ × ℤ) := Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m with hBm_def
  have hBm : Bm.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hfar : ∀ᶠ k in atTop, u k ∉ Bm := hu hBm.compl_mem_cofinite
  -- the vertex `m` steps before `0` lies in the box `Bm`
  have hstep : ∃ᶠ k in atTop, ∃ w ∈ Bm, ∃ q : grid.Walk w (v k), IsGeodesic ω q ∧
      q.getVert m = 0 := by
    refine (hfreq.and_eventually hfar).mono fun k ⟨⟨p, hp, h0⟩, hk⟩ => ?_
    obtain ⟨a, ha, -⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 h0
    have ham : m ≤ a := by
      by_contra hlt
      push Not at hlt
      apply hk
      have hb : p.getVert a ∈ {y : ℤ × ℤ | |y.1 - (u k).1| ≤ (a : ℤ) ∧ |y.2 - (u k).2| ≤ (a : ℤ)} :=
        Trap.getVert_mem_pathBox p a (Set.mem_univ a)
      simp only [ha, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, zero_sub,
        abs_le] at hb
      simp only [hBm_def, Set.mem_prod, Set.mem_Icc]
      omega
    refine ⟨p.getVert (a - m), ?_, p.drop (a - m), Trap.isGeodesic_drop hp _, ?_⟩
    · have hb : (p.drop (a - m)).getVert m ∈ {y : ℤ × ℤ | |y.1 - (p.getVert (a - m)).1| ≤ (m : ℤ) ∧
          |y.2 - (p.getVert (a - m)).2| ≤ (m : ℤ)} :=
        Trap.getVert_mem_pathBox (p.drop (a - m)) m (Set.mem_univ m)
      simp only [SimpleGraph.Walk.drop_getVert, Nat.sub_add_cancel ham, ha, Set.mem_ofPred_eq,
        Prod.fst_zero, Prod.snd_zero, zero_sub, abs_le] at hb
      simp only [hBm_def, Set.mem_prod, Set.mem_Icc]
      omega
    · rw [SimpleGraph.Walk.drop_getVert, Nat.sub_add_cancel ham, ha]
  -- pigeonhole over the finite box
  obtain ⟨w, -, hw⟩ : ∃ w ∈ Bm, ∃ᶠ k in atTop, ∃ q : grid.Walk w (v k), IsGeodesic ω q ∧
      q.getVert m = 0 := by
    by_contra hno
    have hev : ∀ᶠ k in atTop, ∀ w ∈ Bm,
        ¬ ∃ q : grid.Walk w (v k), IsGeodesic ω q ∧ q.getVert m = 0 :=
      (Filter.eventually_all_finite hBm).2 fun w hw =>
        Filter.not_frequently.1 fun h => hno ⟨w, hw, h⟩
    obtain ⟨k, ⟨w, hw, hq⟩, hk⟩ := (hstep.and_eventually hev).exists
    exact hk w hw hq
  -- all-target convergence from `w`
  obtain ⟨φ, hφ, hφq⟩ := Filter.extraction_of_frequently_atTop hw
  choose q hq hq0 using hφq
  have hdir : IsDirectedIn (contactArc μ ρ) (fun n => v (φ n)) :=
    ⟨hv.1.comp hφ.tendsto_atTop, hv.2.comp hφ.tendsto_atTop⟩
  obtain ⟨n, hn⟩ := (hs.tendsto w (fun n => v (φ n)) hdir q hq m).exists
  exact ⟨w, (hn m le_rfl).symm.trans (hq0 n)⟩

/-- **Sector case, pathwise**: on the event of the sector theorem for `ρ`, with
targets directed in `S_ρ` and escaping sources, the midpoint event occurs only finitely often. -/
theorem eventually_notMem_midEvent (hpos : ∀ e : Edge, 0 < ω e)
    (hs : Sector.IsSectorFamily μ ρ ω G) {u v : ℕ → ℤ × ℤ} (hu : Tendsto u atTop cofinite)
    (hv : IsDirectedIn (contactArc μ ρ) v) : ∀ᶠ k in atTop, ω ∉ MidEvent (u k) (v k) := by
  by_contra hfreq
  have hfreq' : ∃ᶠ k in atTop, ω ∈ MidEvent (u k) (v k) :=
    (Filter.not_eventually.1 hfreq).mono fun k hk => not_not.1 hk
  choose w hw using exists_anc_of_frequently hs hu hv hfreq'
  have hinj : Function.Injective w := by
    intro m m' h
    refine isRay_injective_of_pos hpos (hs.mem (w m)).1.2 ?_
    show G (w m) m = G (w m) m'
    rw [hw m, h, hw m']
  exact Set.infinite_of_injective_forall_mem (s := {z | ∃ n, G z n = 0}) hinj (fun m => ⟨m, hw m⟩)
    (hs.finite_anc 0)

/-- **Sector case**: for deterministic targets directed in a fixed `S_ρ` and
escaping sources, the midpoint probability tends to zero (dominated convergence). -/
theorem midpoint_sector [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) {u v : ℕ → ℤ × ℤ}
    (hu : Tendsto u atTop cofinite) (hv : IsDirectedIn (contactArc μ ρ) v) :
    Tendsto (fun k => P (MidEvent (u k) (v k))) atTop (𝓝 0) := by
  obtain ⟨G, -, hG⟩ := Sector.sector hP hμ hsmooth hρ
  have hae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ MidEvent (u k) (v k) ↔ ω ∈ (∅ : Set Config) := by
    filter_upwards [hG, AhlbergHoffman.ae_pos_and_existsUnique_geodesic P hP] with ω hs hpos
    filter_upwards [eventually_notMem_midEvent hpos.1 hs hu hv] with k hk
    simp [hk]
  simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    MeasurableSet.empty (fun k => measurableSet_midEvent (u k) (v k)) hae

/-- **The midpoint problem**: for deterministic escaping `u_k`, `v_k`, the probability that
some geodesic walk from `u_k` to `v_k` visits `0` tends to zero. -/
theorem midpoint_problem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (u v : ℕ → ℤ × ℤ) (hu : Tendsto u atTop cofinite) (hv : Tendsto v atTop cofinite) :
    Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support})
      atTop (𝓝 0) := by
  obtain ⟨μ, hμ⟩ := AhlbergHoffman.exists_isShapeNorm P hP
  have hsm := smooth hP hμ
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a further subsequence along which the directions of the targets converge
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : Plane) 1).tendsto_subseq
    (x := fun n => unitDir (v (ns n))) fun n => mem_closedBall_zero_iff.2 (norm_unitDir_le _)
  have hlim : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hvs : Tendsto (fun n => v (ns (φ n))) atTop cofinite := hv.comp hlim
  have ha1 : ‖a‖ = 1 := by
    have h1 : Tendsto (fun n => ‖unitDir (v (ns (φ n)))‖) atTop (𝓝 ‖a‖) := ha.norm
    have h2 : ∀ᶠ n in atTop, ‖unitDir (v (ns (φ n)))‖ = 1 :=
      (hvs.eventually (Filter.eventually_cofinite_ne 0)).mono fun n hn => Sector.norm_unitDir hn
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun n hn => hn.symm))
  -- the targets are directed in the contact sector of a support at the limit direction
  obtain ⟨ρ, hρ, haρ⟩ := exists_isSupporting_mem_contactArc (μ := μ) ha1
  exact ⟨φ, midpoint_sector (u := fun n => u (ns (φ n))) (v := fun n => v (ns (φ n))) hP hμ hsm
    hρ (hu.comp hlim) ⟨hvs, ha.mono_right (nhds_le_nhdsSet haρ)⟩⟩

end AhlbergHoffman.R418.Deductions
