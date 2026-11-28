/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.GapSet
public import AhlbergHoffman.A2.PartE.Route.TightBracket
public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.InteriorCylinder
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal

/-!
# The interior tight rays `𝓘_u^*(x; ω)`

First step of the proof of the interior-graph proposition, using the definitions of `Core/TightGraph.lean` (cut at `G_a(x)` for the
root `x`, applicability read at the root `x`).

* `T2GraphGood Ga Gb D F ω` — the pointwise facts at one environment used by the construction: metric, the two
  canonical families, the variation path, interior rays strictly between `G_a(x)`, `G_b(x)` and any interior ray
  (`ae_gap_exists_interior_between`), and the clauses of the fusion collection `F`; `ae_t2GraphGood` gives it almost
  surely from the hypotheses. (The covariance clauses are not part of
  it: they need the parameter match `ae_rParam_tau_match_route`, see `T2GraphCov`.)
* Members of the collection strictly below and strictly above every interior ray, at its root
  (`t2Graph_member_below`, `t2Graph_member_above`); hence applicable lower and upper members at every
  `u ∈ (0, 𝔏(ω))` and every root (`ae_exists_applicable_route`), and an applicable lower member is strictly below an
  applicable upper member (`t2Graph_endsLT_of_applicable`).
* `ae_levelReady_closed_route`: ready levels exist (the members of `𝒪_J(x)` fork from `G_a(x)`), and at a ready
  level the level set is closed (it lies in the arc between an applicable pair; the other order constraints are arcs
  or redundant; tightness of the first `m` edges depends on finitely many coordinates).
* `ae_tightInterval_subset_gapRays_route`: the rays of `𝓘_u^*(x)` lie between two members of `𝒪_J(x)`, hence in
  `𝒪_J(x)`.
* `ae_tightInterval_nonempty_route`: the ready level sets are nonempty (`exists_tightRay_in_bracket` between the
  largest applicable lower and the smallest applicable upper member of index `≤ m`), compact and decreasing, and their
  intersection is `𝓘_u^*(x)`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The pointwise facts at one environment `ω` used by the construction of `𝒢_u(ω)`. -/
structure T2GraphGood (Ga Gb : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray)
    (ω : Config) : Prop where
  metric : IsMetricConfig ω
  Ga_fam : IsFamilyAt Ga ω
  Gb_fam : IsFamilyAt Gb ω
  path : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))
  between : ∀ x : Vertex, ∀ h ∈ rays ω x, EndsCCW (Ga ω x) h (Gb ω x) →
    (∃ w ∈ rays ω x, EndsCCW (Ga ω x) w (Gb ω x) ∧ EndsCCW (Ga ω x) w h ∧ EndsCCW w h (Gb ω x)) ∧
    (∃ w ∈ rays ω x, EndsCCW (Ga ω x) w (Gb ω x) ∧ EndsCCW (Ga ω x) h w ∧ EndsCCW h w (Gb ω x))
  members : ∀ i, IsAllRootFamily ω (F ω i) ∧ ∀ x, F ω i x ∈ gapRays Ga Gb ω x
  approx : ∀ v : Vertex, ∀ h ∈ gapRays Ga Gb ω v, ∀ (n : ℕ) (Fs : Finset Vertex) (ε : ℝ), 0 < ε →
    ∃ i, (∀ k ≤ n, F ω i v k = h k) ∧ ∀ z ∈ Fs, ∀ (hF : F ω i v ∈ rays ω v) (hh : h ∈ rays ω v),
      |rayBusemann ω (F ω i v) v z hF - rayBusemann ω h v z hh| < ε

/-- The pointwise content of an environmental coalescing family holds almost surely. -/
private theorem t2Base_ae_isFamilyAt {P : Measure Config} {H : Config → Vertex → Ray}
    (hH : IsCoalescingFamily P H) : ∀ᵐ ω ∂P, IsFamilyAt H ω := by
  obtain ⟨-, hray, hcov, hcoal⟩ := hH
  filter_upwards [hray, hcov, hcoal] with ω h1 h2 h3
  exact ⟨h1, h3, fun z x => h2 x z⟩

/-- `T2GraphGood` holds almost surely. -/
theorem ae_t2GraphGood (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) : ∀ᵐ ω ∂P, T2GraphGood Ga Gb D F ω := by
  filter_upwards [ae_isMetricConfig P hP, t2Base_ae_isFamilyAt hGa.1, t2Base_ae_isFamilyAt hGb.1, hD.path,
    ae_gap_exists_interior_between P hP hab hGa hGb, hF.2.2] with ω h1 h2 h3 h4 h5 h6
  have hint : ∃ x g, Interior Ga Gb ω x g := ⟨_, _, (h4.selected_interior 0).2⟩
  exact ⟨h1, h2, h3, h4, h5, (h6 hint).1, (h6 hint).2⟩

/-! ### Closed sets of rays -/

/-- Tightness of the first `m` steps is a closed condition (pointwise discrete topology). -/
theorem t2Graph_isClosed_steps (ω : Config) (B : Cocycle) (m : ℕ) :
    IsClosed {γ : Ray | ∀ k < m, B (γ k) (γ (k + 1)) = (passageTime ω (γ k) (γ (k + 1)) : ℝ)} := by
  have h : {γ : Ray | ∀ k < m, B (γ k) (γ (k + 1)) = (passageTime ω (γ k) (γ (k + 1)) : ℝ)} =
      ⋂ k ∈ Iio m, {γ : Ray | B (γ k) (γ (k + 1)) = (passageTime ω (γ k) (γ (k + 1)) : ℝ)} :=
    Set.ext fun _ => ⟨fun h => Set.mem_iInter₂.2 fun k hk => h k hk,
      fun h k hk => Set.mem_iInter₂.1 h k hk⟩
  rw [h]
  refine isClosed_biInter fun k _ => ?_
  have hc : Continuous fun γ : Ray => (γ k, γ (k + 1)) :=
    (continuous_apply k).prodMk (continuous_apply (k + 1))
  exact (isClosed_discrete {p : Vertex × Vertex | B p.1 p.2 = (passageTime ω p.1 p.2 : ℝ)}).preimage hc

/-- The `⪯`-interval between two rays from `x` with `p ≺ q` is closed. -/
theorem t2Graph_isClosed_Icc {ω : Config} (hm : IsMetricConfig ω) {E : Ray} {x : Vertex}
    {p q : Ray} (hp : p ∈ rays ω x) (hq : q ∈ rays ω x) (hpq : EndsLE E p q) (hqp : ¬ EndsLE E q p) :
    IsClosed {γ | γ ∈ rays ω x ∧ EndsLE E p γ ∧ EndsLE E γ q} := by
  have hne : p ≠ q := by
    intro h
    subst h
    exact hqp (Or.inl (rayArcs_coalesce_refl _))
  rw [endsLE_interval_eq_arc (ω := ω) (x := x) hpq]
  exact isClosed_arc hm hp hq hne

/-- A lower constraint `r ⪯ γ`, with `r ≺ q`, restricted to the interval `[p, q]` is closed. -/
private theorem t2Base_isClosed_lower {ω : Config} (hm : IsMetricConfig ω) {E : Ray}
    (hE : E ∈ rays ω (E 0)) {x : Vertex} {p q r : Ray} (hp : p ∈ rays ω x) (hq : q ∈ rays ω x)
    (hr : r ∈ rays ω x) (hpq : EndsLE E p q) (hqp : ¬ EndsLE E q p) (hrq : EndsLE E r q)
    (hqr : ¬ EndsLE E q r) :
    IsClosed {γ | γ ∈ rays ω x ∧ EndsLE E p γ ∧ EndsLE E γ q ∧ EndsLE E r γ} := by
  by_cases hrp : EndsLE E r p
  · convert t2Graph_isClosed_Icc hm hp hq hpq hqp using 1
    ext γ
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, hrp.trans h.2.1⟩⟩
  · have hpr : EndsLE E p r :=
      (endsLE_or_endsLT hm hE (rayArcs_mem_rays_self hp) (rayArcs_mem_rays_self hr)).resolve_right
        fun h => hrp h.endsLE
    convert t2Graph_isClosed_Icc hm hr hq hrq hqr using 1
    ext γ
    exact ⟨fun h => ⟨h.1, h.2.2.2, h.2.2.1⟩, fun h => ⟨h.1, hpr.trans h.2.1, h.2.2, h.2.1⟩⟩

/-- An upper constraint `γ ⪯ s`, with `p ≺ s`, restricted to the interval `[p, q]` is closed. -/
private theorem t2Base_isClosed_upper {ω : Config} (hm : IsMetricConfig ω) {E : Ray}
    (hE : E ∈ rays ω (E 0)) {x : Vertex} {p q s : Ray} (hp : p ∈ rays ω x) (hq : q ∈ rays ω x)
    (hs : s ∈ rays ω x) (hpq : EndsLE E p q) (hqp : ¬ EndsLE E q p) (hps : EndsLE E p s)
    (hsp : ¬ EndsLE E s p) :
    IsClosed {γ | γ ∈ rays ω x ∧ EndsLE E p γ ∧ EndsLE E γ q ∧ EndsLE E γ s} := by
  by_cases hqs : EndsLE E q s
  · convert t2Graph_isClosed_Icc hm hp hq hpq hqp using 1
    ext γ
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, h.2.2.trans hqs⟩⟩
  · have hsq : EndsLE E s q :=
      (endsLE_or_endsLT hm hE (rayArcs_mem_rays_self hs) (rayArcs_mem_rays_self hq)).resolve_right
        fun h => hqs h.endsLE
    convert t2Graph_isClosed_Icc hm hp hs hps hsp using 1
    ext γ
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.trans hsq, h.2.2⟩⟩

/-- A maximal element of a nonempty finite set of indices for a total transitive relation. -/
theorem t2Graph_exists_max {R : ℕ → ℕ → Prop} (htr : ∀ a b c, R a b → R b c → R a c)
    (htot : ∀ a b, R a b ∨ R b a) (s : Finset ℕ) (hs : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, R b a := by
  refine Finset.Nonempty.cons_induction (motive := fun s _ => ∃ a ∈ s, ∀ b ∈ s, R b a) ?_ ?_ hs
  · intro a
    refine ⟨a, Finset.mem_singleton_self a, fun b hb => ?_⟩
    rw [Finset.mem_singleton.1 hb]
    exact (htot a a).elim id id
  · intro a s ha hs ih
    obtain ⟨m, hm, hmax⟩ := ih
    rcases htot a m with h | h
    · refine ⟨m, Finset.mem_cons.2 (Or.inr hm), fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact h
      · exact hmax b hb
    · refine ⟨a, Finset.mem_cons_self a s, fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact (htot b b).elim id id
      · exact htr b m a (hmax b hb) h

/-- Prefixes that differ at length `k` differ at every length `m ≥ k`. -/
theorem t2Graph_pathPrefix_ne_mono {g h : Ray} {k m : ℕ} (hne : pathPrefix g k ≠ pathPrefix h k)
    (hkm : k ≤ m) : pathPrefix g m ≠ pathPrefix h m := by
  induction m, hkm using Nat.le_induction with
  | base => exact hne
  | succ m _ ih => exact fun e => ih (pathPrefix_eq_of_succ_eq e)

/-- A ray agreeing with `w` on its first `k + 1` vertices lies in the cylinder of the `k`-prefix of `w`. -/
theorem t2Graph_mem_cyl_of_agree {ω : Config} {v : Vertex} {w g : Ray} (hg : g ∈ rays ω v) {k : ℕ}
    (hgj : ∀ j ≤ k, g j = w j) : g ∈ cyl ω v (pathPrefix w k) := by
  refine ⟨hg, fun j hj => ?_⟩
  have hjk : j < k := by rwa [length_pathPrefix] at hj
  rw [getElem_pathPrefix]
  exact hgj (j + 1) (by omega)

section Pointwise

variable {Ga Gb : Config → Vertex → Ray} {D : VarData} {F : Config → ℕ → Vertex → Ray} {ω : Config}

theorem T2GraphGood.Ga_rays (hω : T2GraphGood Ga Gb D F ω) (x : Vertex) : Ga ω x ∈ rays ω x :=
  hω.Ga_fam.1 x

theorem T2GraphGood.Ga_coal (hω : T2GraphGood Ga Gb D F ω) (x y : Vertex) :
    Coalesce (Ga ω x) (Ga ω y) :=
  hω.Ga_fam.2.1 x y

theorem T2GraphGood.F_rays (hω : T2GraphGood Ga Gb D F ω) (i : ℕ) (x : Vertex) : F ω i x ∈ rays ω x :=
  (hω.members i).1.1 x

theorem T2GraphGood.F_coal (hω : T2GraphGood Ga Gb D F ω) (i : ℕ) (x y : Vertex) :
    Coalesce (F ω i x) (F ω i y) :=
  (hω.members i).1.2 x y

theorem T2GraphGood.F_ccw (hω : T2GraphGood Ga Gb D F ω) (i : ℕ) (x : Vertex) :
    EndsCCW (Ga ω x) (F ω i x) (Gb ω x) :=
  ((hω.members i).2 x).2

/-- The cut ray `G_a(x)` is a ray from its own root. -/
theorem T2GraphGood.Ga_self (hω : T2GraphGood Ga Gb D F ω) (x : Vertex) : Ga ω x ∈ rays ω (Ga ω x 0) :=
  rayArcs_mem_rays_self (hω.Ga_rays x)

/-- Change of the cut root: the cut orders at `G_a(x)` and `G_a(y)` agree. -/
theorem T2GraphGood.endsLE_cut_iff (hω : T2GraphGood Ga Gb D F ω) (x y : Vertex) (g h : Ray) :
    EndsLE (Ga ω x) g h ↔ EndsLE (Ga ω y) g h :=
  endsLE_congr (hω.Ga_coal x y) (rayArcs_coalesce_refl g) (rayArcs_coalesce_refl h)

/-- Lower applicability does not depend on the root. -/
theorem T2GraphGood.lowerApplicable_iff (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} (x y : Vertex) (i : ℕ) :
    LowerApplicable Ga D F ω u x i ↔ LowerApplicable Ga D F ω u y i :=
  exists_congr fun _ => and_congr Iff.rfl
    (endsLE_congr (hω.Ga_coal x y) (hω.F_coal i x y) (rayArcs_coalesce_refl _))

/-- Upper applicability does not depend on the root. -/
theorem T2GraphGood.upperApplicable_iff (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} (x y : Vertex) (i : ℕ) :
    UpperApplicable Ga D F ω u x i ↔ UpperApplicable Ga D F ω u y i :=
  exists_congr fun _ => and_congr Iff.rfl
    (endsLE_congr (hω.Ga_coal x y) (rayArcs_coalesce_refl _) (hω.F_coal i x y))

/-! ### S2: members strictly below and above interior rays -/

/-- A member of the collection strictly below an interior ray `s`, in the order at its root `v`. -/
theorem t2Graph_member_below (hω : T2GraphGood Ga Gb D F ω) {v : Vertex} {s : Ray}
    (hs : Interior Ga Gb ω v s) : ∃ i, EndsCCW (Ga ω v) (F ω i v) s := by
  obtain ⟨w, hw, hwGb, hws, -⟩ := (hω.between v s hs.1 hs.2).1
  have hw0 : w 0 = v := hw.1
  have hGa0 : Ga ω v 0 = w 0 := by rw [hw0]; exact (hω.Ga_rays v).1
  have hs0 : s 0 = w 0 := by rw [hw0]; exact hs.1.1
  obtain ⟨k, hk1, hk2⟩ := exists_pathPrefix_ne_of_endsCCW hGa0 hs0 hws
  obtain ⟨i, hi, -⟩ := hω.approx v w ⟨hw, hwGb⟩ k ∅ 1 one_pos
  refine ⟨i, forall_endsCCW_of_mem_cyl hω.metric (hω.Ga_rays v) hs.1 hws (mem_cyl_pathPrefix hw k) ?_ ?_ _
    (t2Graph_mem_cyl_of_agree (hω.F_rays i v) hi)⟩
  · rw [length_pathPrefix]; exact hk1
  · rw [length_pathPrefix]; exact hk2

/-- A member of the collection strictly above an interior ray `s`, in the order at its root `v`. -/
theorem t2Graph_member_above (hω : T2GraphGood Ga Gb D F ω) {v : Vertex} {s : Ray}
    (hs : Interior Ga Gb ω v s) : ∃ i, EndsCCW (Ga ω v) s (F ω i v) := by
  obtain ⟨w, hw, hwGb, -, hsw⟩ := (hω.between v s hs.1 hs.2).2
  have hw0 : w 0 = v := hw.1
  have hGb0 : Gb ω v 0 = w 0 := by rw [hw0]; exact (hω.Gb_fam.1 v).1
  have hs0 : s 0 = w 0 := by rw [hw0]; exact hs.1.1
  obtain ⟨k, hk1, hk2⟩ := exists_pathPrefix_ne_of_endsCCW hs0 hGb0 hsw
  obtain ⟨i, hi, -⟩ := hω.approx v w ⟨hw, hwGb⟩ k ∅ 1 one_pos
  have h := forall_endsCCW_of_mem_cyl hω.metric hs.1 (hω.Gb_fam.1 v) hsw (mem_cyl_pathPrefix hw k)
    (by rw [length_pathPrefix]; exact hk1) (by rw [length_pathPrefix]; exact hk2) _
    (t2Graph_mem_cyl_of_agree (hω.F_rays i v) hi)
  exact ⟨i, rayArcs_ccw_left hs.2 h⟩

/-- Lower half: an applicable lower member at every `u > 0` and every root. -/
theorem t2Graph_exists_lower (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} (hu : 0 < u) (x : Vertex) :
    ∃ i, LowerApplicable Ga D F ω u x i := by
  obtain ⟨n, hn⟩ := hω.path.exists_selected_lt hu
  obtain ⟨i, hi⟩ := t2Graph_member_below hω (hω.path.selected_interior n).2
  refine ⟨i, n, hn, Or.inr (Or.inr ?_)⟩
  exact (PartB.GapSetAux.endsCCW_congr_coalesce_all (hω.Ga_coal _ x) (hω.F_coal i _ x)
    (rayArcs_coalesce_refl _)).1 hi

/-- Upper half: an applicable upper member at every `u < 𝔏(ω)` and every root. -/
theorem t2Graph_exists_upper (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} (hu : u < D.L ω) (x : Vertex) :
    ∃ i, UpperApplicable Ga D F ω u x i := by
  obtain ⟨m, hm⟩ := hω.path.exists_lt_selected hu
  obtain ⟨i, hi⟩ := t2Graph_member_above hω (hω.path.selected_interior m).2
  refine ⟨i, m, hm, Or.inr (Or.inr ?_)⟩
  exact (PartB.GapSetAux.endsCCW_congr_coalesce_all (hω.Ga_coal _ x) (rayArcs_coalesce_refl _)
    (hω.F_coal i _ x)).1 hi

/-- An applicable lower member is strictly below an applicable upper member. -/
theorem t2Graph_endsLT_of_applicable (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} {x : Vertex} {i j : ℕ}
    (hi : LowerApplicable Ga D F ω u x i) (hj : UpperApplicable Ga D F ω u x j) :
    EndsLT (Ga ω x) (F ω i x) (F ω j x) := by
  obtain ⟨n, hn, hFn⟩ := hi
  obtain ⟨m, hm, hFm⟩ := hj
  have hccw : EndsCCW (Ga ω x) (D.σ ω n) (D.σ ω m) :=
    (PartB.GapSetAux.endsCCW_congr_coalesce_all (hω.Ga_coal 0 x) (rayArcs_coalesce_refl _)
      (rayArcs_coalesce_refl _)).1 (hω.path.selected_order n m (hn.trans hm))
  exact endsLT_trans_endsLE (hFn.trans_endsLT (Or.inr hccw)) hFm

/-! ### Ready levels and closedness -/

/-- Readiness is monotone in the level. -/
theorem t2Graph_levelReady_mono {u : ℝ} {x : Vertex} {m n : ℕ} (h : LevelReady Ga D F ω u x m)
    (hmn : m ≤ n) : LevelReady Ga D F ω u x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

/-- A member of `𝒪_J(x)` forks from the cut ray `G_a(x)`. -/
theorem t2Graph_exists_fork (hω : T2GraphGood Ga Gb D F ω) (i : ℕ) (x : Vertex) :
    ∃ k, pathPrefix (Ga ω x) k ≠ pathPrefix (F ω i x) k := by
  have hF0 : F ω i x 0 = x := (hω.F_rays i x).1
  have hGa0 : Ga ω x 0 = F ω i x 0 := (hω.Ga_rays x).1.trans hF0.symm
  have hGb0 : Gb ω x 0 = F ω i x 0 := (hω.Gb_fam.1 x).1.trans hF0.symm
  obtain ⟨k, hk, -⟩ := exists_pathPrefix_ne_of_endsCCW hGa0 hGb0 (hω.F_ccw i x)
  exact ⟨k, Ne.symm hk⟩

/-- Some level is ready. -/
theorem t2Graph_exists_levelReady (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} (hu : u ∈ Ioo 0 (D.L ω))
    (x : Vertex) : ∃ m, LevelReady Ga D F ω u x m := by
  obtain ⟨i₁, h₁⟩ := t2Graph_exists_lower hω hu.1 x
  obtain ⟨i₂, h₂⟩ := t2Graph_exists_upper hω hu.2 x
  obtain ⟨k₁, hk₁⟩ := t2Graph_exists_fork hω i₁ x
  obtain ⟨k₂, hk₂⟩ := t2Graph_exists_fork hω i₂ x
  exact ⟨i₁ + i₂ + k₁ + k₂, i₁, by omega, i₂, by omega, h₁, h₂,
    t2Graph_pathPrefix_ne_mono hk₁ (by omega), t2Graph_pathPrefix_ne_mono hk₂ (by omega)⟩

/-- A ready level set is closed. -/
theorem t2Graph_isClosed_tightLevel (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} {x : Vertex} {m : ℕ}
    (hm : LevelReady Ga D F ω u x m) : IsClosed (tightLevel Ga D F ω u x m) := by
  obtain ⟨i0, hi0, j0, hj0, hl, hup, -, -⟩ := hm
  have hmet := hω.metric
  have hE := hω.Ga_self x
  have hp := hω.F_rays i0 x
  have hq := hω.F_rays j0 x
  have hlt := t2Graph_endsLT_of_applicable hω hl hup
  have hC0 : IsClosed (rays ω x ∩ {γ : Ray | ∀ k < m,
      D.b ω u (γ k) (γ (k + 1)) = (passageTime ω (γ k) (γ (k + 1)) : ℝ)}) :=
    (isCompact_rays' ω x).isClosed.inter (t2Graph_isClosed_steps ω (D.b ω u) m)
  have hL : ∀ i, IsClosed {γ : Ray | γ ∈ rays ω x ∧ EndsLE (Ga ω x) (F ω i0 x) γ ∧
      EndsLE (Ga ω x) γ (F ω j0 x) ∧
      (i ≤ m → LowerApplicable Ga D F ω u x i → EndsLE (Ga ω x) (F ω i x) γ)} := by
    intro i
    by_cases hi : i ≤ m ∧ LowerApplicable Ga D F ω u x i
    · have hlt' := t2Graph_endsLT_of_applicable hω hi.2 hup
      convert t2Base_isClosed_lower hmet hE hp hq (hω.F_rays i x) hlt.endsLE hlt.not_endsLE hlt'.endsLE
        hlt'.not_endsLE using 1
      ext γ
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 hi.1 hi.2⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, fun _ _ => h.2.2.2⟩⟩
    · convert t2Graph_isClosed_Icc hmet hp hq hlt.endsLE hlt.not_endsLE using 1
      ext γ
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
        fun h => ⟨h.1, h.2.1, h.2.2, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩⟩
  have hU : ∀ i, IsClosed {γ : Ray | γ ∈ rays ω x ∧ EndsLE (Ga ω x) (F ω i0 x) γ ∧
      EndsLE (Ga ω x) γ (F ω j0 x) ∧
      (i ≤ m → UpperApplicable Ga D F ω u x i → EndsLE (Ga ω x) γ (F ω i x))} := by
    intro i
    by_cases hi : i ≤ m ∧ UpperApplicable Ga D F ω u x i
    · have hlt' := t2Graph_endsLT_of_applicable hω hl hi.2
      convert t2Base_isClosed_upper hmet hE hp hq (hω.F_rays i x) hlt.endsLE hlt.not_endsLE hlt'.endsLE
        hlt'.not_endsLE using 1
      ext γ
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 hi.1 hi.2⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, fun _ _ => h.2.2.2⟩⟩
    · convert t2Graph_isClosed_Icc hmet hp hq hlt.endsLE hlt.not_endsLE using 1
      ext γ
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
        fun h => ⟨h.1, h.2.1, h.2.2, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩⟩
  have heq : tightLevel Ga D F ω u x m =
      ((rays ω x ∩ {γ : Ray | ∀ k < m,
        D.b ω u (γ k) (γ (k + 1)) = (passageTime ω (γ k) (γ (k + 1)) : ℝ)}) ∩
        ⋂ i, {γ : Ray | γ ∈ rays ω x ∧ EndsLE (Ga ω x) (F ω i0 x) γ ∧ EndsLE (Ga ω x) γ (F ω j0 x) ∧
          (i ≤ m → LowerApplicable Ga D F ω u x i → EndsLE (Ga ω x) (F ω i x) γ)}) ∩
        ⋂ i, {γ : Ray | γ ∈ rays ω x ∧ EndsLE (Ga ω x) (F ω i0 x) γ ∧ EndsLE (Ga ω x) γ (F ω j0 x) ∧
          (i ≤ m → UpperApplicable Ga D F ω u x i → EndsLE (Ga ω x) γ (F ω i x))} := by
    ext γ
    constructor
    · rintro ⟨-, hγ, hstep, hlow, hupc⟩
      have h1 := hlow i0 hi0 hl
      have h2 := hupc j0 hj0 hup
      exact ⟨⟨⟨hγ, hstep⟩, Set.mem_iInter.2 fun i => ⟨hγ, h1, h2, fun a b => hlow i a b⟩⟩,
        Set.mem_iInter.2 fun i => ⟨hγ, h1, h2, fun a b => hupc i a b⟩⟩
    · rintro ⟨⟨⟨hγ, hstep⟩, hL'⟩, hU'⟩
      exact ⟨hγ.1, hγ, hstep, fun i a b => (Set.mem_iInter.1 hL' i).2.2.2 a b,
        fun i a b => (Set.mem_iInter.1 hU' i).2.2.2 a b⟩
  rw [heq]
  exact (hC0.inter (isClosed_iInter hL)).inter (isClosed_iInter hU)

/-- A ready level set is compact. -/
theorem t2Graph_isCompact_tightLevel (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} {x : Vertex} {m : ℕ}
    (hm : LevelReady Ga D F ω u x m) : IsCompact (tightLevel Ga D F ω u x m) :=
  (isCompact_rays' ω x).of_isClosed_subset (t2Graph_isClosed_tightLevel hω hm) fun _ hγ => hγ.2.1

/-! ### The tight rays are interior -/

/-- The rays of `𝓘_u^*(x)` are interior. -/
theorem t2Graph_tightInterval_subset_gapRays (hω : T2GraphGood Ga Gb D F ω) {u : ℝ}
    (hu : u ∈ Ioo 0 (D.L ω)) (x : Vertex) : tightInterval Ga D F ω u x ⊆ gapRays Ga Gb ω x := by
  intro γ hγ
  obtain ⟨i0, hl⟩ := t2Graph_exists_lower hω hu.1 x
  obtain ⟨j0, hup⟩ := t2Graph_exists_upper hω hu.2 x
  obtain ⟨h0, ⟨hγr, -⟩, hlow, hupc⟩ := hγ
  have hp : EndsLE (Ga ω x) (F ω i0 x) γ := hlow i0 hl
  have hq : EndsLE (Ga ω x) γ (F ω j0 x) := hupc j0 hup
  have hγx : γ ∈ rays ω x := by rw [← h0]; exact hγr
  refine ⟨hγx, ?_⟩
  have hpi := hω.F_ccw i0 x
  have hqi := hω.F_ccw j0 x
  rcases hq with hq | hq | hq
  · exact PartD.flowOrd_second (PartA.coalesce_symmetric hq) hqi
  · exfalso
    have hγp : EndsLE (Ga ω x) γ (F ω i0 x) := Or.inr (Or.inl hq)
    have hpγ := coalesce_of_endsLE_of_endsLE hp hγp
    have hpE := PartA.coalesce_trans hpγ hq
    have := PartD.flowOrd_first (PartA.coalesce_symmetric hpE) hpi
    exact (PartA.endsCCW_pairwise_ne this).1 rfl
  · exact PartA.endsCCW_trans hq hqi

/-! ### Nonemptiness -/

/-- A ready level set is nonempty: a tight ray between the largest applicable lower member and the smallest
applicable upper member of index `≤ m` (`exists_tightRay_in_bracket`). -/
theorem t2Graph_tightLevel_nonempty (hω : T2GraphGood Ga Gb D F ω) {u : ℝ}
    (hu : u ∈ D.nodes ω ∩ Ioo 0 (D.L ω)) (x : Vertex) {m : ℕ} (hm : LevelReady Ga D F ω u x m) :
    (tightLevel Ga D F ω u x m).Nonempty := by
  classical
  obtain ⟨i0, hi0, j0, hj0, hl, hup, -, -⟩ := hm
  have hmet := hω.metric
  have hmem : ∀ i, F ω i x ∈ rays ω x := fun i => hω.F_rays i x
  have htot : ∀ a b, EndsLE (Ga ω x) (F ω a x) (F ω b x) ∨ EndsLE (Ga ω x) (F ω b x) (F ω a x) :=
    fun a b => (endsLE_or_endsLT hmet (hω.Ga_self x) (rayArcs_mem_rays_self (hmem a))
      (rayArcs_mem_rays_self (hmem b))).imp_right fun h => h.endsLE
  obtain ⟨a, ha, hmax⟩ := t2Graph_exists_max (R := fun a b => EndsLE (Ga ω x) (F ω a x) (F ω b x))
    (fun a b c h1 h2 => h1.trans h2) htot
    ((Finset.range (m + 1)).filter fun i => LowerApplicable Ga D F ω u x i)
    ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi0), hl⟩⟩
  obtain ⟨b, hb, hmin⟩ := t2Graph_exists_max (R := fun a b => EndsLE (Ga ω x) (F ω b x) (F ω a x))
    (fun a b c h1 h2 => h2.trans h1) (fun a b => (htot a b).symm)
    ((Finset.range (m + 1)).filter fun i => UpperApplicable Ga D F ω u x i)
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj0), hup⟩⟩
  obtain ⟨-, n, hn, hFn⟩ := Finset.mem_filter.1 ha
  obtain ⟨-, n', hn', hFn'⟩ := Finset.mem_filter.1 hb
  have hcut := hω.endsLE_cut_iff x 0
  have hF'b : EndsCCW (Ga ω 0) (F ω b x) (Gb ω 0) :=
    (PartB.GapSetAux.endsCCW_congr_coalesce_all (hω.Ga_coal x 0) (rayArcs_coalesce_refl _)
      (hω.Gb_fam.2.1 x 0)).1 (hω.F_ccw b x)
  have htcl : u ∈ closure (range (D.τ ω)) := by
    rw [← sidePhase_nodes_eq_closure_range hω.path]
    exact hu.1
  obtain ⟨k, hk, hak, hkb, htk⟩ := exists_tightRay_in_bracket hmet hω.Gb_fam.2.1 hω.path
    htcl hu.2 (hmem a) (hmem b) hF'b hn hn' ((hcut _ _).1 hFn) ((hcut _ _).1 hFn')
  have hak' := (hcut _ _).2 hak
  have hkb' := (hcut _ _).2 hkb
  refine ⟨k, hk.1, hk, fun j _ => htk.2 j, fun i hi hlow => ?_, fun i hi hupc => ?_⟩
  · exact (hmax i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), hlow⟩)).trans hak'
  · exact hkb'.trans (hmin i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), hupc⟩))

/-- `𝓘_u^*(x)` is the intersection of the level sets from any level on. -/
theorem t2Graph_tightInterval_eq_iInter_add (ω : Config) (u : ℝ) (x : Vertex) (m₀ : ℕ) :
    tightInterval Ga D F ω u x = ⋂ m, tightLevel Ga D F ω u x (m₀ + m) := by
  rw [tightInterval_eq_iInter_tightLevel]
  ext γ
  simp only [Set.mem_iInter]
  exact ⟨fun h m => h (m₀ + m), fun h m => tightLevel_antitone ω u x (Nat.le_add_left m m₀) (h m)⟩

/-- `𝓘_u^*(x)` is closed. -/
theorem t2Graph_isClosed_tightInterval (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} (hu : u ∈ Ioo 0 (D.L ω))
    (x : Vertex) : IsClosed (tightInterval Ga D F ω u x) := by
  obtain ⟨m₀, hm₀⟩ := t2Graph_exists_levelReady hω hu x
  rw [t2Graph_tightInterval_eq_iInter_add ω u x m₀]
  exact isClosed_iInter fun m => t2Graph_isClosed_tightLevel hω
    (t2Graph_levelReady_mono hm₀ (Nat.le_add_right m₀ m))

/-- `𝓘_u^*(x)` is nonempty. -/
theorem t2Graph_tightInterval_nonempty (hω : T2GraphGood Ga Gb D F ω) {u : ℝ}
    (hu : u ∈ D.nodes ω ∩ Ioo 0 (D.L ω)) (x : Vertex) : (tightInterval Ga D F ω u x).Nonempty := by
  obtain ⟨m₀, hm₀⟩ := t2Graph_exists_levelReady hω hu.2 x
  have hready : ∀ m, LevelReady Ga D F ω u x (m₀ + m) := fun m =>
    t2Graph_levelReady_mono hm₀ (Nat.le_add_right m₀ m)
  rw [t2Graph_tightInterval_eq_iInter_add ω u x m₀]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun m => tightLevel_antitone ω u x (by omega)) (fun m => t2Graph_tightLevel_nonempty hω hu x (hready m))
    (t2Graph_isCompact_tightLevel hω (hready 0)) fun m => t2Graph_isClosed_tightLevel hω (hready m)

end Pointwise

/-! ### The almost sure statements -/

/-- Almost surely, for every `u ∈ K(ω) ∩ (0, 𝔏(ω))` and every root `x`, applicable lower and upper members
exist. -/
theorem ae_exists_applicable_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) :
    ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
      (∃ i, LowerApplicable Ga D F ω u x i) ∧ ∃ i, UpperApplicable Ga D F ω u x i := by
  filter_upwards [ae_t2GraphGood P hP hab hGa hGb hD hF] with ω hω u hu x
  exact ⟨t2Graph_exists_lower hω hu.2.1 x, t2Graph_exists_upper hω hu.2.2 x⟩

/-- Almost surely, ready levels exist and the ready level sets are closed. -/
theorem ae_levelReady_closed_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) :
    ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
      (∃ m, LevelReady Ga D F ω u x m) ∧
        ∀ m, LevelReady Ga D F ω u x m → IsClosed (tightLevel Ga D F ω u x m) := by
  filter_upwards [ae_t2GraphGood P hP hab hGa hGb hD hF] with ω hω u hu x
  exact ⟨t2Graph_exists_levelReady hω hu.2 x, fun m hm => t2Graph_isClosed_tightLevel hω hm⟩

/-- Almost surely, the rays of `𝓘_u^*(x; ω)` lie in `𝒪_J(x)`. -/
theorem ae_tightInterval_subset_gapRays_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) :
    ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
      tightInterval Ga D F ω u x ⊆ gapRays Ga Gb ω x := by
  filter_upwards [ae_t2GraphGood P hP hab hGa hGb hD hF] with ω hω u hu x
  exact t2Graph_tightInterval_subset_gapRays hω hu.2 x

/-- Almost surely, `𝓘_u^*(x; ω)` is nonempty. -/
theorem ae_tightInterval_nonempty_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) :
    ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex, (tightInterval Ga D F ω u x).Nonempty := by
  filter_upwards [ae_t2GraphGood P hP hab hGa hGb hD hF] with ω hω u hu x
  exact t2Graph_tightInterval_nonempty hω hu x

end AhlbergHoffman.A2.PartE
