/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelMeasurable
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelWitnessAux

/-!
# Helpers: the closed family of rays through a witnessing path

Part III, Section 2. For a witnessing path `W` from `a` and a configuration `ω`
the step words of the rays from `a` that start with `W` and all of whose prefixes are cofinally
feasible with the level condition form a set `levelWitFam`. As a family over the configurations
it is `𝓕`-closed (the tests are Borel by `levelMeas_*`), and for a fixed configuration it is
nonempty as soon as `W` is witnessing (König, using that the filter of terminals tends to infinity).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.Bigeo (IsFClosed)
open AhlbergHoffman.Bigeo.Part1 (stepPath stepPath_congr)

variable {a : ℤ × ℤ} (F : Filter (ℤ × ℤ)) (δ : ℝ) (lev : ℤ)
  (L : List (Σ u : ℤ × ℤ, grid.Walk u a)) (v : ℤ × ℤ)

/-- The test of a terminal `z` for the witnessing path `W` (prescription and level inequality). -/
@[expose] def levelWitTest {a' : ℤ × ℤ} (W : grid.Walk a a') (ω : Config) (z : ℤ × ℤ) : Prop :=
  (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (lev : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z

/-- A terminal passing the test of `W` whose geodesic from `a` has length `> m` and follows the
vertex path `g` up to step `m`. -/
@[expose] def levelWitPref {a' : ℤ × ℤ} (W : grid.Walk a a') (ω : Config) (m : ℕ)
    (g : ℕ → ℤ × ℤ) (z : ℤ × ℤ) : Prop :=
  levelWitTest δ lev L v W ω z ∧
    ∃ p : grid.Walk a z, IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = g l

/-- The prefix `g[0..m]` of the vertex path `g` is cofinally feasible for `W`. -/
@[expose] def levelWitFeas {a' : ℤ × ℤ} (W : grid.Walk a a') (ω : Config) (m : ℕ)
    (g : ℕ → ℤ × ℤ) : Prop :=
  ∃ᶠ z in F, levelWitPref δ lev L v W ω m g z

/-- Step words of rays starting with `W`, all of whose prefixes of length `≤ m` are feasible. -/
@[expose] def levelWitFamAt (r : Σ a' : ℤ × ℤ, grid.Walk a a') (m : ℕ) (ω : Config) :
    Set (ℕ → Fin 4) :=
  {ξ | (∀ l ≤ r.2.length, stepPath a ξ l = r.2.getVert l) ∧
    levelWitFeas F δ lev L v r.2 ω m (stepPath a ξ)}

/-- Step words of rays starting with `W`, all of whose prefixes are cofinally feasible. -/
@[expose] def levelWitFam (r : Σ a' : ℤ × ℤ, grid.Walk a a') (ω : Config) : Set (ℕ → Fin 4) :=
  ⋂ m : ℕ, levelWitFamAt F δ lev L v r m ω

variable {F δ lev L v}

theorem mem_levelWitFam_iff {r : Σ a' : ℤ × ℤ, grid.Walk a a'} {ω : Config} {ξ : ℕ → Fin 4} :
    ξ ∈ levelWitFam F δ lev L v r ω ↔ (∀ l ≤ r.2.length, stepPath a ξ l = r.2.getVert l) ∧
      ∀ m, levelWitFeas F δ lev L v r.2 ω m (stepPath a ξ) := by
  simp only [levelWitFam, levelWitFamAt, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨(h 0).1, fun m => (h m).2⟩
  · intro h m
    exact ⟨h.1, h.2 m⟩

/-! ### Elementary properties of the tests -/

theorem levelWitTest_nil {a' : ℤ × ℤ} {W : grid.Walk a a'} {ω : Config} {z : ℤ × ℤ}
    (hL : (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L)
    (hz : levelWitTest δ lev L v W ω z) :
    ∃ p : grid.Walk a z, IsGeodesic ω p ∧ W.length < p.length ∧
      ∀ l ≤ W.length, p.getVert l = W.getVert l := by
  obtain ⟨p, hp1, hp2, hp3⟩ := hz.1 ⟨a, SimpleGraph.Walk.nil⟩ hL
  exact ⟨p, hp1, by simpa using hp2, fun l hl => by simpa using hp3 l (by simpa using hl)⟩

theorem levelWitPref_congr {a' : ℤ × ℤ} {W : grid.Walk a a'} {ω : Config} {m : ℕ}
    {g g' : ℕ → ℤ × ℤ} (hg : ∀ l ≤ m, g l = g' l) (z : ℤ × ℤ) :
    levelWitPref δ lev L v W ω m g z ↔ levelWitPref δ lev L v W ω m g' z := by
  unfold levelWitPref
  refine and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h l hl => (h l hl).trans (hg l hl),
      fun h l hl => (h l hl).trans (hg l hl).symm⟩

theorem levelWitFeas_congr {a' : ℤ × ℤ} {W : grid.Walk a a'} {ω : Config} {m : ℕ}
    {g g' : ℕ → ℤ × ℤ} (hg : ∀ l ≤ m, g l = g' l) :
    levelWitFeas F δ lev L v W ω m g ↔ levelWitFeas F δ lev L v W ω m g' := by
  unfold levelWitFeas
  exact ⟨fun h => h.mono fun z hz => (levelWitPref_congr hg z).1 hz,
    fun h => h.mono fun z hz => (levelWitPref_congr hg z).2 hz⟩

theorem levelWitPref_mono {a' : ℤ × ℤ} {W : grid.Walk a a'} {ω : Config} {m m' : ℕ}
    {g : ℕ → ℤ × ℤ} (hm : m ≤ m') {z : ℤ × ℤ} (hz : levelWitPref δ lev L v W ω m' g z) :
    levelWitPref δ lev L v W ω m g z := by
  obtain ⟨ht, p, hp1, hp2, hp3⟩ := hz
  exact ⟨ht, p, hp1, lt_of_le_of_lt hm hp2, fun l hl => hp3 l (hl.trans hm)⟩

/-! ### Measurability -/

theorem levelWit_measurableSet_exists_geodesic (z : ℤ × ℤ) (R : grid.Walk a z → Prop) :
    MeasurableSet {ω : Config | ∃ p : grid.Walk a z, IsGeodesic ω p ∧ R p} := by
  have h := levelMeas_measurableSet_forall_geodesic [()] (fun _ : Unit => a) z (fun _ p => R p)
  convert h using 1
  ext ω
  simp

theorem measurableSet_levelWitTest {a' : ℤ × ℤ} (W : grid.Walk a a') (z : ℤ × ℤ) :
    MeasurableSet {ω : Config | levelWitTest δ lev L v W ω z} :=
  (levelMeas_measurableSet_forall_geodesic L (fun x => x.1) z
      (fun x p => (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l)).inter
    (levelMeas_measurableSet_deleted_le δ lev {f | f ∈ W.edges} a v z)

theorem measurableSet_levelWitPref {a' : ℤ × ℤ} (W : grid.Walk a a') (m : ℕ) (g : ℕ → ℤ × ℤ)
    (z : ℤ × ℤ) : MeasurableSet {ω : Config | levelWitPref δ lev L v W ω m g z} :=
  (measurableSet_levelWitTest W z).inter
    (levelWit_measurableSet_exists_geodesic z fun p => m < p.length ∧ ∀ l ≤ m, p.getVert l = g l)

theorem measurableSet_levelWitFeas {T : ℕ → Set (ℤ × ℤ)}
    (hT : F.HasBasis (fun _ : ℕ => True) T) {a' : ℤ × ℤ} (W : grid.Walk a a') (m : ℕ)
    (g : ℕ → ℤ × ℤ) : MeasurableSet {ω : Config | levelWitFeas F δ lev L v W ω m g} :=
  levelMeas_frequently hT fun z => measurableSet_levelWitPref W m g z

/-- The family of step words of rays through `W` is `𝓕`-closed over the configurations. -/
theorem isFClosed_levelWitFam {T : ℕ → Set (ℤ × ℤ)} (hT : F.HasBasis (fun _ : ℕ => True) T)
    (r : Σ a' : ℤ × ℤ, grid.Walk a a') :
    IsFClosed (fun ω : Config => levelWitFam F δ lev L v r ω) := by
  refine AhlbergHoffman.Bigeo.Part1.isFClosed_iInter fun m => ?_
  refine levelWit_isFClosed_of_finiteDep
    (fun ξ ω => (∀ l ≤ r.2.length, stepPath a ξ l = r.2.getVert l) ∧
      levelWitFeas F δ lev L v r.2 ω m (stepPath a ξ)) (max r.2.length m) ?_ ?_
  · intro ξ η hξη ω
    have hag : ∀ l ≤ max r.2.length m, stepPath a ξ l = stepPath a η l :=
      stepPath_congr a (m := max r.2.length m) hξη
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => ?_, (levelWitFeas_congr fun l hl => ?_).1 h2⟩
      · rw [← hag l (le_trans hl (le_max_left _ _))]; exact h1 l hl
      · exact hag l (le_trans hl (le_max_right _ _))
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => ?_, (levelWitFeas_congr fun l hl => ?_).2 h2⟩
      · rw [hag l (le_trans hl (le_max_left _ _))]; exact h1 l hl
      · exact hag l (le_trans hl (le_max_right _ _))
  · intro ξ
    exact (MeasurableSet.const _).inter (measurableSet_levelWitFeas hT r.2 m (stepPath a ξ))

/-! ### Nonemptiness (König) -/

/-- A witnessing path gives a ray through all its feasible prefixes. -/
theorem levelWitFam_nonempty (hF : F ≤ cofinite)
    (hL : (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L)
    (r : Σ a' : ℤ × ℤ, grid.Walk a a') (ω : Config)
    (hr : ∃ᶠ z in F, levelWitTest δ lev L v r.2 ω z) :
    (levelWitFam F δ lev L v r ω).Nonempty := by
  classical
  -- the sets of words feasible up to level `m`
  have hcl : ∀ m, IsClosed (levelWitFamAt F δ lev L v r m ω) := by
    intro m
    refine levelWit_isClosed_of_finiteDep _ (max r.2.length m) fun ξ η hξη => ?_
    have hag : ∀ l ≤ max r.2.length m, stepPath a ξ l = stepPath a η l :=
      stepPath_congr a (m := max r.2.length m) hξη
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => ?_, (levelWitFeas_congr fun l hl => ?_).1 h2⟩
      · rw [← hag l (le_trans hl (le_max_left _ _))]; exact h1 l hl
      · exact hag l (le_trans hl (le_max_right _ _))
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => ?_, (levelWitFeas_congr fun l hl => ?_).2 h2⟩
      · rw [hag l (le_trans hl (le_max_left _ _))]; exact h1 l hl
      · exact hag l (le_trans hl (le_max_right _ _))
  have hmono : ∀ m, levelWitFamAt F δ lev L v r (m + 1) ω ⊆ levelWitFamAt F δ lev L v r m ω := by
    intro m ξ hξ
    refine ⟨hξ.1, hξ.2.mono fun z hz => levelWitPref_mono (Nat.le_succ m) hz⟩
  have hne : ∀ m, (levelWitFamAt F δ lev L v r m ω).Nonempty := by
    intro m
    set N : ℕ := max r.2.length m with hN
    set B := AhlbergHoffman.Bigeo.Part1.peierlsBox a m with hB
    have hBF : (↑B : Set (ℤ × ℤ))ᶜ ∈ F :=
      hF (Filter.mem_cofinite.2 (by simp))
    have hfreq : ∃ᶠ z in F, levelWitTest δ lev L v r.2 ω z ∧ z ∈ (↑B : Set (ℤ × ℤ))ᶜ :=
      hr.and_eventually hBF
    have key : ∀ z : ℤ × ℤ, ∃ u : Fin N → Fin 4, levelWitTest δ lev L v r.2 ω z →
        z ∈ (↑B : Set (ℤ × ℤ))ᶜ → ∃ p : grid.Walk a z, IsGeodesic ω p ∧ m < p.length ∧
          r.2.length < p.length ∧ (∀ l ≤ r.2.length, p.getVert l = r.2.getVert l) ∧
          ∀ l ≤ N, stepPath a (levelWitExt N u) l = p.getVert l := by
      intro z
      by_cases hz : levelWitTest δ lev L v r.2 ω z ∧ z ∈ (↑B : Set (ℤ × ℤ))ᶜ
      · obtain ⟨p, hp1, hp2, hp3⟩ := levelWitTest_nil hL hz.1
        have hpm : m < p.length :=
          levelWit_lt_length_of_not_mem_box m hz.2 p
        obtain ⟨ξ, hξ⟩ := levelWit_exists_stepPath_walk p
        refine ⟨fun i : Fin N => ξ i, fun _ _ => ⟨p, hp1, hpm, hp2, hp3, fun l hl => ?_⟩⟩
        have hlp : l ≤ p.length := by omega
        rw [← hξ l hlp]
        exact stepPath_congr a (m := N) (fun i hi => levelWitExt_prefix N ξ hi) l hl
      · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
    choose φ hφ using key
    obtain ⟨u, hu⟩ := levelWit_frequently_fiber φ hfreq
    obtain ⟨z₀, ⟨hz₀1, hz₀2⟩, hz₀3⟩ := hu.exists
    obtain ⟨p₀, -, -, -, hp₀3, hp₀4⟩ := hφ z₀ hz₀1 hz₀2
    rw [hz₀3] at hp₀4
    refine ⟨levelWitExt N u, fun l hl => ?_, ?_⟩
    · rw [hp₀4 l (le_trans hl (le_max_left _ _))]
      exact hp₀3 l hl
    · refine hu.mono fun z hz => ?_
      obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
      obtain ⟨p, hp1, hp2, -, -, hp4⟩ := hφ z hz1 hz2
      rw [hz3] at hp4
      exact ⟨hz1, p, hp1, hp2, fun l hl =>
        (hp4 l (le_trans hl (le_max_right _ _))).symm⟩
  have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m => levelWitFamAt F δ lev L v r m ω) hmono hne (hcl 0).isCompact hcl
  exact this

/-- A word of the family supplies, in every tail, a terminal passing the test of `W` whose geodesic
from `a` has length `> k` and follows the first `k` steps of the word. -/
theorem exists_levelWitPref_of_mem_fam {T : ℕ → Set (ℤ × ℤ)}
    (hT : F.HasBasis (fun _ : ℕ => True) T) {r : Σ a' : ℤ × ℤ, grid.Walk a a'} {ω : Config}
    {ξ : ℕ → Fin 4} (hξ : ξ ∈ levelWitFam F δ lev L v r ω) (k : ℕ) :
    ∃ c ∈ T k, levelWitPref δ lev L v r.2 ω k (stepPath a ξ) c := by
  have hk : T k ∈ F := hT.mem_of_mem trivial
  exact ((mem_levelWitFam_iff.1 hξ).2 k).and_eventually hk |>.exists.imp fun c hc => ⟨hc.2, hc.1⟩

end AhlbergHoffman.A2.Prescribed
