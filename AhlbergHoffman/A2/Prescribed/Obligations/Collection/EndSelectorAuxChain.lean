/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndSelectorAux

/-!
# The selected stage chain is an end

Helpers for `exists_borel_endSelector` (Part III, Section 2): at a metric
configuration satisfying the closure hypothesis, the stage chain of a feasible prefix consists of
feasible prescriptions of the shape required by `exists_isRepresentedEnd_of_chain`, the coordinates
read off the stages agree with the end it produces, and so the selected family has all the required
properties.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.Prescribed

/-- The trivial path at the new site belongs to every extension. -/
theorem endSelExt_mem_nil (v : ℤ × ℤ) (s : EndSelState) (q : EndSelCand s.1 v) :
    (⟨q.1, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u q.1) ∈ (endSelExt v s q).2 :=
  List.mem_cons_self

/-- The old paths, continued by the new segment, belong to every extension. -/
theorem endSelExt_mem_old (v : ℤ × ℤ) (s : EndSelState) (q : EndSelCand s.1 v)
    (x : Σ u : ℤ × ℤ, grid.Walk u s.1) (hx : x ∈ s.2) :
    (⟨x.1, x.2.append q.2.1⟩ : Σ u : ℤ × ℤ, grid.Walk u q.1) ∈ (endSelExt v s q).2 :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩))

/-- The path from the new site belongs to every extension. -/
theorem endSelExt_mem_new (v : ℤ × ℤ) (s : EndSelState) (q : EndSelCand s.1 v) :
    (⟨v, q.2.2⟩ : Σ u : ℤ × ℤ, grid.Walk u q.1) ∈ (endSelExt v s q).2 :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- A continued old path of a state, extended by a nonempty segment, is longer. -/
theorem endSelExt_exists_old (v : ℤ × ℤ) (s : EndSelState) (q : EndSelCand s.1 v)
    (x : Σ u : ℤ × ℤ, grid.Walk u s.1) (hx : x ∈ s.2) (l : ℕ) (hl : l ≤ x.2.length)
    (hW : 0 < q.2.1.length) :
    ∃ x' ∈ (endSelExt v s q).2, x'.1 = x.1 ∧ l + 1 ≤ x'.2.length := by
  refine ⟨⟨x.1, x.2.append q.2.1⟩, endSelExt_mem_old v s q x hx, rfl, ?_⟩
  show l + 1 ≤ (x.2.append q.2.1).length
  rw [SimpleGraph.Walk.length_append]
  omega

/-- The prefix itself belongs to the initial state. -/
theorem endSelInit_mem_origin (c : Σ a : ℤ × ℤ, grid.Walk 0 a) :
    (⟨0, c.2⟩ : Σ u : ℤ × ℤ, grid.Walk u c.1) ∈ (endSelInit c).2 :=
  List.mem_cons_self

/-- The trivial path at the end of the prefix belongs to the initial state. -/
theorem endSelInit_mem_nil (c : Σ a : ℤ × ℤ, grid.Walk 0 a) :
    (⟨c.1, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u c.1) ∈ (endSelInit c).2 :=
  List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- At a metric configuration with the level inclusions, every feasible prescription containing the
trivial path at its last site has a good extension at every further site. -/
theorem endSel_exists_good (F : Filter (ℤ × ℤ)) (δ : ℝ) (hδ : 0 < δ) (ω : Config)
    (hω : IsMetricConfig ω)
    (hcl : ∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
      (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
      ∀ (v : ℤ × ℤ) (J : ℤ → Set Config),
        (∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
          (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
            ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
          ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
            deletedPassageTime ω {f | f ∈ W.edges} v z}) →
        ∀ h : ℤ, ω ∈ J h → ω ∈ J (h + 1))
    (v : ℤ × ℤ) (s : EndSelState)
    (hs : (⟨s.1, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u s.1) ∈ s.2)
    (hf : endSelFeas F ω s) : ∃ q, endSelGood F ω v s q := by
  obtain ⟨J, hJ⟩ : ∃ J : ℤ → Set Config, ∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ)
      (W : grid.Walk s.1 a'), ∃ᶠ z in F,
      (∀ x ∈ s.2, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω s.1 z : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z} := ⟨_, fun _ => rfl⟩
  obtain ⟨a', W, ρ, hW, hfe⟩ :=
    exists_feasible_extension ω hω F δ hδ s.1 s.2 hs v J hJ (hcl s.1 s.2 hs v J hJ) hf
  exact ⟨⟨a', W, ρ⟩, hW, hfe⟩

/-- A geodesic with a vertex at index `n` before its end has a nonempty geodesic tail. -/
theorem endSel_exists_tail {ω : Config} {u z : ℤ × ℤ} (p : grid.Walk u z) (hg : IsGeodesic ω p)
    (n : ℕ) (hn : n < p.length) (b : ℤ × ℤ) (hb : p.getVert n = b) :
    ∃ p' : grid.Walk b z, IsGeodesic ω p' ∧ 0 < p'.length := by
  subst hb
  exact ⟨p.drop n, R418.Trap.isGeodesic_drop hg n, by rw [SimpleGraph.Walk.drop_length]; omega⟩

/-- A feasible prefix at the origin gives a feasible initial state. -/
theorem endSel_feas_init (F : Filter (ℤ × ℤ)) (ω : Config) (c : Σ a : ℤ × ℤ, grid.Walk 0 a)
    (hc : ∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic ω p ∧ c.2.length < p.length ∧
      ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l) :
    endSelFeas F ω (endSelInit c) := by
  refine hc.mono ?_
  rintro z ⟨p, hg, hlen, hpre⟩ x hx
  rcases List.mem_cons.1 hx with rfl | hx2
  · exact ⟨p, hg, hlen, hpre⟩
  · rcases List.mem_cons.1 hx2 with rfl | hx3
    · obtain ⟨p', hg', hpos⟩ := endSel_exists_tail p hg c.2.length hlen c.1
        (by rw [hpre _ le_rfl, SimpleGraph.Walk.getVert_length])
      refine ⟨p', hg', hpos, ?_⟩
      intro l hl
      have hl0 : l = 0 := Nat.le_zero.1 hl
      subst hl0
      exact SimpleGraph.Walk.getVert_zero p'
    · exact absurd hx3 List.not_mem_nil

/-- The invariants of the stage chain: every stage is feasible and contains the trivial path at its
last site. -/
theorem endSelStage_inv (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ) (c : Σ a : ℤ × ℤ, grid.Walk 0 a)
    (ω : Config)
    (hext : ∀ (v : ℤ × ℤ) (s : EndSelState),
      (⟨s.1, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u s.1) ∈ s.2 → endSelFeas F ω s →
        ∃ q, endSelGood F ω v s q)
    (hc : endSelFeas F ω (endSelInit c)) (k : ℕ) :
    endSelFeas F ω (endSelStage F T hT site c ω k) ∧
      (⟨(endSelStage F T hT site c ω k).1, SimpleGraph.Walk.nil⟩ :
        Σ u : ℤ × ℤ, grid.Walk u (endSelStage F T hT site c ω k).1) ∈
          (endSelStage F T hT site c ω k).2 := by
  induction k with
  | zero =>
    exact ⟨hc, endSelInit_mem_nil c⟩
  | succ k ih =>
    have hg := endSelSel_good F T hT (site k) _ ω (hext (site k) _ ih.2 ih.1)
    exact ⟨hg.2, endSelExt_mem_nil _ _ _⟩

/-- The selected candidate is good at every stage. -/
theorem endSelStage_good (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ) (c : Σ a : ℤ × ℤ, grid.Walk 0 a)
    (ω : Config)
    (hext : ∀ (v : ℤ × ℤ) (s : EndSelState),
      (⟨s.1, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u s.1) ∈ s.2 → endSelFeas F ω s →
        ∃ q, endSelGood F ω v s q)
    (hc : endSelFeas F ω (endSelInit c)) (k : ℕ) :
    endSelGood F ω (site k) (endSelStage F T hT site c ω k)
      (endSelSel F T hT (site k) (endSelStage F T hT site c ω k) ω) :=
  endSelSel_good F T hT (site k) _ ω
    (hext (site k) _ (endSelStage_inv F T hT site c ω hext hc k).2
      (endSelStage_inv F T hT site c ω hext hc k).1)

/-- Every start `y = site k₀` has a prescribed path of length at least `l` at stage `k₀ + 1 + l`. -/
theorem endSelStage_path (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ) (c : Σ a : ℤ × ℤ, grid.Walk 0 a)
    (ω : Config)
    (hgood : ∀ k, endSelGood F ω (site k) (endSelStage F T hT site c ω k)
      (endSelSel F T hT (site k) (endSelStage F T hT site c ω k) ω))
    (y : ℤ × ℤ) (k₀ : ℕ) (hk₀ : site k₀ = y) (l : ℕ) :
    ∃ x ∈ (endSelStage F T hT site c ω (k₀ + 1 + l)).2, x.1 = y ∧ l ≤ x.2.length := by
  induction l with
  | zero =>
    refine ⟨⟨site k₀, (endSelSel F T hT (site k₀) (endSelStage F T hT site c ω k₀) ω).2.2⟩, ?_,
      hk₀, Nat.zero_le _⟩
    exact endSelExt_mem_new (site k₀) (endSelStage F T hT site c ω k₀)
      (endSelSel F T hT (site k₀) (endSelStage F T hT site c ω k₀) ω)
  | succ l ih =>
    obtain ⟨x, hx, hxy, hl⟩ := ih
    have hW := (hgood (k₀ + 1 + l)).1
    obtain ⟨x', hx', hx'y, hl'⟩ := endSelExt_exists_old (site (k₀ + 1 + l))
      (endSelStage F T hT site c ω (k₀ + 1 + l))
      (endSelSel F T hT (site (k₀ + 1 + l)) (endSelStage F T hT site c ω (k₀ + 1 + l)) ω) x hx l
      hl hW
    exact ⟨x', hx', hx'y.trans hxy, hl'⟩

/-- The coordinates read off a state agree with any end that follows all the prescribed paths. -/
theorem endSelPhi_eq (y : ℤ × ℤ) (l : ℕ) (s : EndSelState) (H₀ : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : ∀ x ∈ s.2, ∀ l' ≤ x.2.length, H₀ x.1 l' = x.2.getVert l')
    (h : ∃ x ∈ s.2, x.1 = y ∧ l ≤ x.2.length) : endSelPhi y l s = H₀ y l := by
  unfold endSelPhi
  split_ifs
  obtain ⟨hx, hxy, hl⟩ := Classical.choose_spec h
  rw [← hH _ hx l hl, hxy]

/-- The end selected for a prefix `c`: the coordinate `(y, l)` is read from stage `k_y + 1 + l`,
where `site k_y = y`. -/
noncomputable def endSelEnd (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ) (kidx : ℤ × ℤ → ℕ)
    (c : Σ a : ℤ × ℤ, grid.Walk 0 a) (ω : Config) (y : ℤ × ℤ) (l : ℕ) : ℤ × ℤ :=
  endSelPhi y l (endSelStage F T hT site c ω (kidx y + 1 + l))

theorem measurable_endSelEnd (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ) (kidx : ℤ × ℤ → ℕ)
    (c : Σ a : ℤ × ℤ, grid.Walk 0 a) (y : ℤ × ℤ) (l : ℕ) :
    Measurable fun ω : Config => endSelEnd F T hT site kidx c ω y l :=
  measurable_endSelCoord F T hT site c y l (kidx y + 1 + l)

/-- **Validity of the selected end.** At a metric configuration with the level inclusions, the end
selected for a feasible prefix is represented at every vertex, starts with the prefix, and is the
joint prefix limit along one sequence of terminals tending to `F`. -/
theorem endSelEnd_spec (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (hTmono : Antitone T) (δ : ℝ) (hδ : 0 < δ)
    (site : ℕ → ℤ × ℤ) (hsite : Function.Surjective site) (kidx : ℤ × ℤ → ℕ)
    (hk : ∀ y, site (kidx y) = y) (ω : Config) (hω : IsMetricConfig ω)
    (hcl : ∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
      (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
      ∀ (v : ℤ × ℤ) (J : ℤ → Set Config),
        (∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
          (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
            ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
          ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
            deletedPassageTime ω {f | f ∈ W.edges} v z}) →
        ∀ h : ℤ, ω ∈ J h → ω ∈ J (h + 1))
    (c : Σ a : ℤ × ℤ, grid.Walk 0 a)
    (hc : ∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic ω p ∧ c.2.length < p.length ∧
      ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l) :
    IsRepresentedEnd ω (endSelEnd F T hT site kidx c ω) ∧
      (∀ l ≤ c.2.length, endSelEnd F T hT site kidx c ω 0 l = c.2.getVert l) ∧
        ∃ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F ∧ ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
          ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧
            ∀ l ≤ m, p.getVert l = endSelEnd F T hT site kidx c ω y l := by
  have hinit := endSel_feas_init F ω c hc
  have hext : ∀ (v : ℤ × ℤ) (s : EndSelState),
      (⟨s.1, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u s.1) ∈ s.2 → endSelFeas F ω s →
        ∃ q, endSelGood F ω v s q :=
    fun v s hs hf => endSel_exists_good F δ hδ ω hω hcl v s hs hf
  have hinv := endSelStage_inv F T hT site c ω hext hinit
  have hgood := endSelStage_good F T hT site c ω hext hinit
  obtain ⟨H₀, ζ, hrep, hζ, hpath, hconv⟩ := exists_isRepresentedEnd_of_chain ω hω F T hT hTmono
    site hsite (fun k => (endSelStage F T hT site c ω k).1)
    (fun k => (endSelStage F T hT site c ω k).2) (hinv 0).2 (fun k => (hinv k).1)
    (fun k => ⟨(endSelSel F T hT (site k) (endSelStage F T hT site c ω k) ω).2.1,
      (endSelSel F T hT (site k) (endSelStage F T hT site c ω k) ω).2.2, (hgood k).1, rfl⟩)
  have hHeq : ∀ y l, endSelEnd F T hT site kidx c ω y l = H₀ y l := fun y l =>
    endSelPhi_eq y l _ H₀ (fun x hx l' hl' => hpath _ x hx l' hl')
      (endSelStage_path F T hT site c ω hgood y (kidx y) (hk y) l)
  have hfun : endSelEnd F T hT site kidx c ω = H₀ := funext fun y => funext fun l => hHeq y l
  refine ⟨hfun ▸ hrep, fun l hl => ?_, ζ, hζ, fun y m => ?_⟩
  · rw [hHeq]
    exact hpath 0 ⟨0, c.2⟩ (endSelInit_mem_origin c) l hl
  · filter_upwards [hconv y m] with k hk'
    obtain ⟨p, hp, hm, hpre⟩ := hk'
    exact ⟨p, hp, hm, fun l hl => (hpre l hl).trans (hHeq y l).symm⟩

end AhlbergHoffman.A2.Prescribed
