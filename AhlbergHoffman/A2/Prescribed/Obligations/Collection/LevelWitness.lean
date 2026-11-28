/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelMeasurable
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelWitnessAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelWitnessAuxFamily
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Borel selection of a level witness
Part III, Section 2 (lem:collection: first witnessing W, first witnessing terminal in each tail, first recurring step).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Borel selection of a level witness** (Part III, Section 2). On `J_h` there are measurable
selections of a witnessing finite path `W`, of terminals `z_k` in the tails `T k` witnessing the prescription and the
deleted-distance inequality, and of a ray `g` from `a` starting with `W` whose prefixes are the prefixes of the
geodesics from `a` to `z_k` for all late `k`. (The trivial path at `a` is among the prescribed paths, so `W` is
a prefix of the geodesic from `a` to each `z_k`.) -/
theorem exists_borel_level_witness (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (_hTmono : Antitone T) (hF : F ≤ cofinite) (δ : ℝ)
    (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a))
    (hL : (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L) (v : ℤ × ℤ)
    (J : ℤ → Set Config)
    (hJ : ∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
      (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z}) (h : ℤ) :
    ∃ (W : Config → Σ a' : ℤ × ℤ, grid.Walk a a') (z g : Config → ℕ → ℤ × ℤ),
      (∀ r, MeasurableSet {ω | W ω = r}) ∧ (∀ k, Measurable fun ω => z ω k) ∧
      (∀ k, Measurable fun ω => g ω k) ∧
      ∀ ω ∈ J h, (∀ k, z ω k ∈ T k) ∧
        (∀ k, (∀ x ∈ L, ∃ p : grid.Walk x.1 (z ω k), IsGeodesic ω p ∧
            (x.2.append (W ω).2).length < p.length ∧
            ∀ l ≤ (x.2.append (W ω).2).length, p.getVert l = (x.2.append (W ω).2).getVert l) ∧
          ENNReal.ofReal ((passageTime ω a (z ω k) : ℝ) + (h : ℝ) * δ) ≤
            deletedPassageTime ω {f | f ∈ (W ω).2.edges} v (z ω k)) ∧
        g ω ∈ rays ω a ∧ (∀ l ≤ (W ω).2.length, g ω l = (W ω).2.getVert l) ∧
        ∀ m : ℕ, ∀ᶠ k in atTop, ∃ p : grid.Walk a (z ω k), IsGeodesic ω p ∧ m < p.length ∧
          ∀ l ≤ m, p.getVert l = g ω l := by
  classical
  -- enumerate the finite paths from `a` and the terminals
  have : Nonempty (Σ a' : ℤ × ℤ, grid.Walk a a') := ⟨⟨a, SimpleGraph.Walk.nil⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat (Σ a' : ℤ × ℤ, grid.Walk a a')
  obtain ⟨ez, hez⟩ := exists_surjective_nat (ℤ × ℤ)
  -- for each path `s n` the rays through it with all prefixes feasible form an `𝓕`-closed family
  have hcl : ∀ n, AhlbergHoffman.Bigeo.IsFClosed
      (fun ω : Config => levelWitFam F δ h L v (s n) ω) := fun n => isFClosed_levelWitFam hT (s n)
  choose ξ hξm hξ using fun n => (AhlbergHoffman.Bigeo.Part1.exists_measurable_lexLeast (hcl n)).1
  have hNm : ∀ n, MeasurableSet {ω : Config | (levelWitFam F δ h L v (s n) ω).Nonempty} :=
    fun n => AhlbergHoffman.Bigeo.Part1.measurableSet_nonempty_of_isFClosed (hcl n)
  -- the first witnessing path
  set nsel : Config → ℕ := fun ω => sInf {n | (levelWitFam F δ h L v (s n) ω).Nonempty} with hnsel_def
  have hnsel : Measurable nsel := levelWit_measurable_sInf _ hNm
  set ξsel : Config → ℕ → Fin 4 := fun ω => ξ (nsel ω) ω with hξsel_def
  have hξsel : ∀ i, Measurable fun ω => ξsel ω i := fun i =>
    levelWit_measurable_glue nsel hnsel (fun n ω => ξ n ω i) fun n => hξm n i
  -- the first witnessing terminal in each tail
  set zf : ∀ k : ℕ, ℕ × (Fin k → Fin 4) → Config → ℤ × ℤ := fun k nu ω =>
    ez (sInf {j | ez j ∈ T k ∧ levelWitPref δ h L v (s nu.1).2 ω k
      (AhlbergHoffman.Bigeo.Part1.stepPath a (levelWitExt k nu.2)) (ez j)}) with hzf_def
  have hzf : ∀ k nu, Measurable (zf k nu) := fun k nu =>
    measurable_from_nat.comp (levelWit_measurable_sInf _ fun j =>
      (MeasurableSet.const _).inter (measurableSet_levelWitPref _ _ _ _))
  refine ⟨fun ω => s (nsel ω), fun ω k => zf k (nsel ω, fun i : Fin k => ξsel ω i) ω,
    fun ω k => AhlbergHoffman.Bigeo.Part1.stepPath a (ξsel ω) k, fun r => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · exact hnsel (Set.to_countable {n | s n = r}).measurableSet
  · exact levelWit_measurable_glue (fun ω => (nsel ω, fun i : Fin k => ξsel ω i))
      (hnsel.prodMk (measurable_pi_iff.2 fun i => hξsel i)) (zf k) (hzf k)
  · have hfun : (fun ω => AhlbergHoffman.Bigeo.Part1.stepPath a (ξsel ω) k) = (fun u : Fin k → Fin 4 =>
        AhlbergHoffman.Bigeo.Part1.stepPath a (levelWitExt k u) k) ∘ (fun ω (i : Fin k) => ξsel ω i) :=
      funext fun ω => AhlbergHoffman.Bigeo.Part1.stepPath_congr a (fun i hi => (levelWitExt_prefix k (ξsel ω) hi).symm) k le_rfl
    rw [hfun]
    exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun i => hξsel i)
  · intro ω hω
    rw [hJ h] at hω
    obtain ⟨a', W₀, hW₀⟩ := hω
    obtain ⟨n₀, hn₀⟩ := hs ⟨a', W₀⟩
    have hne : (levelWitFam F δ h L v (s n₀) ω).Nonempty :=
      hn₀ ▸ levelWitFam_nonempty hF hL ⟨a', W₀⟩ ω hW₀
    have hmemS : nsel ω ∈ {n | (levelWitFam F δ h L v (s n) ω).Nonempty} := Nat.sInf_mem ⟨n₀, hne⟩
    have hfam : ξsel ω ∈ levelWitFam F δ h L v (s (nsel ω)) ω := (hξ (nsel ω) ω hmemS).1
    -- the terminals
    have hzk : ∀ k : ℕ, zf k (nsel ω, fun i : Fin k => ξsel ω i) ω ∈ T k ∧
        levelWitPref δ h L v (s (nsel ω)).2 ω k (AhlbergHoffman.Bigeo.Part1.stepPath a (ξsel ω))
          (zf k (nsel ω, fun i : Fin k => ξsel ω i) ω) := by
      intro k
      obtain ⟨c, hcT, hc⟩ := exists_levelWitPref_of_mem_fam hT hfam k
      have hag : ∀ l ≤ k, AhlbergHoffman.Bigeo.Part1.stepPath a (ξsel ω) l = AhlbergHoffman.Bigeo.Part1.stepPath a (levelWitExt k fun i : Fin k => ξsel ω i) l :=
        AhlbergHoffman.Bigeo.Part1.stepPath_congr a (fun i hi => (levelWitExt_prefix k (ξsel ω) hi).symm)
      obtain ⟨j, hj⟩ := hez c
      have hjS : j ∈ {j | ez j ∈ T k ∧ levelWitPref δ h L v (s (nsel ω)).2 ω k
          (AhlbergHoffman.Bigeo.Part1.stepPath a (levelWitExt k fun i : Fin k => ξsel ω i)) (ez j)} :=
        ⟨hj ▸ hcT, hj ▸ (levelWitPref_congr hag c).1 hc⟩
      have := Nat.sInf_mem ⟨j, hjS⟩
      exact ⟨this.1, (levelWitPref_congr hag _).2 this.2⟩
    refine ⟨fun k => (hzk k).1, fun k => (hzk k).2.1, ?_, fun l hl => ?_, fun m => ?_⟩
    · refine R418.Trap.mem_rays_of_approx fun k => ?_
      obtain ⟨p, hp1, hp2, hp3⟩ := (hzk k).2.2
      exact ⟨_, p, hp1, hp2.le, hp3⟩
    · exact (mem_levelWitFam_iff.1 hfam).1 l hl
    · refine Filter.eventually_atTop.2 ⟨m, fun k hk => ?_⟩
      obtain ⟨p, hp1, hp2, hp3⟩ := (hzk k).2.2
      exact ⟨p, hp1, lt_of_le_of_lt hk hp2, fun l hl => hp3 l (hl.trans hk)⟩

end AhlbergHoffman.A2.Prescribed
