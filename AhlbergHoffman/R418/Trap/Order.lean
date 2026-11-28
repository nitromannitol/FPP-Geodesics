/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Compact

/-!
# The `trap` lemma, parts (c) and (d): the end order and the extremes

The end order of a frame (`Trap.Below`): `g` ends below `h` when the first hits of the far lines
`{s = M}` by `R ∘ g` are eventually below those of `R ∘ h` (`Planar.EventuallyBelow`). On
`𝒯_x(S_ρ)` it is a strict total order (`below_total`, `below_asymm`, `below_trans`), and the rays
of a barrier sector below (resp. above) `S_ρ` end below (resp. above) every ray of `𝒯_x(S_ρ)`
(`below_of_dn`, `below_of_up`).

* `eventually_isRightOf_iff_below`: the side of the line of `a` and `b` on which a ray ends is
  decided by the end order (the link of `Planar.eventually_isRightOf_iff`);
* `exists_isTop`: `𝒯_x(S_ρ)` has a greatest element (the *upper extreme*): the strict lower sets
  are relatively open by the trapping rule, and compactness gives the finite intersection
  property. This avoids a cylinder-partition argument and needs no cut ray;
* `tendsto_of_isTop` (part (d)): if `g` is the upper extreme, finite geodesics to targets directed
  in `S_ρ`, on the right of the line of `g` and an upper exterior barrier, converge to `g`.

Lower extremes are the upper extremes of the flipped frame (`Frame.flip`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Trap

variable {ω : Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame}

/-- The end order of a frame: `g` ends below `h`. -/
def Below (F : Frame) (g h : ℕ → ℤ × ℤ) : Prop :=
  Planar.EventuallyBelow (F.R ∘ g) (F.R ∘ h)

theorem below_irrefl (g : ℕ → ℤ × ℤ) : ¬ Below F g g := fun h =>
  Planar.not_eventuallyBelow_and _ _ ⟨h, h⟩

theorem below_asymm {g h : ℕ → ℤ × ℤ} (hgh : Below F g h) : ¬ Below F h g := fun h' =>
  Planar.not_eventuallyBelow_and _ _ ⟨hgh, h'⟩

theorem below_trans {g h k : ℕ → ℤ × ℤ} (hgh : Below F g h) (hhk : Below F h k) : Below F g k :=
  Planar.EventuallyBelow.trans hgh hhk

theorem ne_of_below {g h : ℕ → ℤ × ℤ} (hgh : Below F g h) : g ≠ h := by
  rintro rfl; exact below_irrefl g hgh

theorem flip_below_iff {g h : ℕ → ℤ × ℤ} : Below F.flip g h ↔ Below F h g := by
  have : F.flip.R ∘ g = Planar.reflect ∘ (F.R ∘ g) := rfl
  have h2 : F.flip.R ∘ h = Planar.reflect ∘ (F.R ∘ h) := rfl
  rw [Below, Below, this, h2, Planar.eventuallyBelow_reflect_iff]

/-- The first coordinate goes to `+∞` along a ray ending in a slope cone. -/
theorem tendsto_fst_of_cone (hpos : ∀ e : Edge, 0 < ω e) {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) {a b : ℝ} (hc : ∀ᶠ n in atTop, F.R (g n) ∈ Planar.slopeCone a b) :
    Tendsto (fun n => (F.R (g n)).1) atTop atTop :=
  Planar.tendsto_fst_of_eventually_mem_slopeCone
    (F.injective.comp (isRay_injective_of_pos hpos hg.2)) hc

theorem tendsto_fst_of_mem {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ directedRays ω (contactArc μ ρ) x) :
    Tendsto (fun n => (F.R (g n)).1) atTop atTop :=
  tendsto_fst_of_cone hreg.pos hg.1 (eventually_cone_of_isDirectedIn B hg.2 one_pos)

theorem below_total {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ}
    {g h : ℕ → ℤ × ℤ} (hg : g ∈ directedRays ω (contactArc μ ρ) x)
    (hh : h ∈ directedRays ω (contactArc μ ρ) x) (hne : g ≠ h) : Below F g h ∨ Below F h g :=
  Planar.eventuallyBelow_total_of_treeLike (F.isRay_comp (Glue.isRay_planar hreg.pos hg.1.2))
    (F.isRay_comp (Glue.isRay_planar hreg.pos hh.1.2)) (by simp [hg.1.1, hh.1.1])
    (F.treeLike_comp (Glue.treeLike_of_mem_rays hreg.unique hg.1 hh.1))
    (fun e => hne (funext fun n => F.injective (congrFun e n)))
    (tendsto_fst_of_mem hreg hg) (tendsto_fst_of_mem hreg hh)

/-- Rays of a lower barrier sector end below the rays of `𝒯_x(S_ρ)`. -/
theorem below_of_dn {B : Barriers μ ρ F} (hreg : Regular B ω) {x x' : ℤ × ℤ} {m : ℕ}
    {a g : ℕ → ℤ × ℤ} (ha : a ∈ directedRays ω (contactArc μ (B.dn m)) x)
    (hg : g ∈ directedRays ω (contactArc μ ρ) x') : Below F a g := by
  have hδ : 0 < (F.slope B.ulo - B.dnB m) / 2 := half_pos (by linarith [B.dn_lt m])
  exact eventuallyBelow_of_slopeCone (F.isRay_comp (Glue.isRay_planar hreg.pos ha.1.2))
    (F.isRay_comp (Glue.isRay_planar hreg.pos hg.1.2)) (by linarith [B.dn_lt m])
    (eventually_cone_dn B m ha.2) (eventually_cone_of_isDirectedIn B hg.2 hδ)

/-- Rays of an upper barrier sector end above the rays of `𝒯_x(S_ρ)`. -/
theorem below_of_up {B : Barriers μ ρ F} (hreg : Regular B ω) {x x' : ℤ × ℤ} {n : ℕ}
    {c g : ℕ → ℤ × ℤ} (hc : c ∈ directedRays ω (contactArc μ (B.up n)) x)
    (hg : g ∈ directedRays ω (contactArc μ ρ) x') : Below F g c := by
  have hδ : 0 < (B.upA n - F.slope B.uhi) / 2 := half_pos (by linarith [B.up_gt n])
  exact eventuallyBelow_of_slopeCone (F.isRay_comp (Glue.isRay_planar hreg.pos hg.1.2))
    (F.isRay_comp (Glue.isRay_planar hreg.pos hc.1.2)) (by linarith [B.up_gt n])
    (eventually_cone_of_isDirectedIn B hg.2 hδ) (eventually_cone_up B n hc.2)

/-- Paths directed in `S_ρ` end below the rays of an upper barrier sector. -/
theorem below_of_up_of {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ} {n : ℕ}
    {c g : ℕ → ℤ × ℤ} (hc : c ∈ directedRays ω (contactArc μ (B.up n)) x)
    (hgr : Planar.IsRay Planar.squareLattice (F.R ∘ g)) (hgd : IsDirectedIn (contactArc μ ρ) g) :
    Below F g c := by
  have hδ : 0 < (B.upA n - F.slope B.uhi) / 2 := half_pos (by linarith [B.up_gt n])
  exact eventuallyBelow_of_slopeCone hgr
    (F.isRay_comp (Glue.isRay_planar hreg.pos hc.1.2)) (by linarith [B.up_gt n])
    (eventually_cone_of_isDirectedIn B hgd hδ) (eventually_cone_up B n hc.2)

/-- Barrier rays are not in `𝒯_x(S_ρ)`. -/
theorem notMem_of_up {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ} {n : ℕ}
    {c : ℕ → ℤ × ℤ} (hc : c ∈ directedRays ω (contactArc μ (B.up n)) x) :
    c ∉ directedRays ω (contactArc μ ρ) x := fun h =>
  below_irrefl c (below_of_up hreg hc h)

/-- **Sides and the end order.** For rays `a, b, w` from `x` going to `s = +∞` with `a` below `b`,
and `w` distinct from both, `w` ends on the right of the line of `a` and `b` exactly when it ends
between them. -/
theorem eventually_isRightOf_iff_below_of (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {a b w : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hwadj : ∀ n, grid.Adj (w n) (w (n + 1)))
    (has : Tendsto (fun n => (F.R (a n)).1) atTop atTop)
    (hbs : Tendsto (fun n => (F.R (b n)).1) atTop atTop)
    (hws : Tendsto (fun n => (F.R (w n)).1) atTop atTop) (hab : Below F a b)
    (hoff : ∀ᶠ n in atTop, w n ∉ range a ∪ range b) :
    (∀ᶠ j in atTop, Planar.IsRightOf (line F a b) (F.R (w j))) ↔ Below F a w ∧ Below F w b := by
  have hne : a ≠ b := ne_of_below hab
  have hL := isLine_line (F := F) hpos hu ha hb hne
  obtain ⟨d, hd⟩ : ∃ d, Planar.splitIndex (F.R ∘ a) (F.R ∘ b) = d := ⟨_, rfl⟩
  have hneg : ∀ n : ℕ, 1 ≤ n → line F a b (-(n : ℤ)) = F.R (a (d + n)) := fun n hn => by
    rw [line, Planar.lineOfRays_neg _ _ hn, hd]; rfl
  have hposl : ∀ n : ℕ, line F a b (n : ℤ) = F.R (b (d + n)) := fun n => by
    rw [line, Planar.lineOfRays_natCast, hd]; rfl
  have hshift : Tendsto (fun n : ℕ => d + n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  have hlo : Tendsto (fun n : ℕ => (line F a b (-(n : ℤ))).1) atTop atTop := by
    have h2 : Tendsto (fun n : ℕ => (F.R (a (d + n))).1) atTop atTop := has.comp hshift
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hneg n hn]
  have hhi : Tendsto (fun n : ℕ => (line F a b (n : ℤ)).1) atTop atTop := by
    have h2 : Tendsto (fun n : ℕ => (F.R (b (d + n))).1) atTop atTop := hbs.comp hshift
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    show _ = (line F a b (n : ℤ)).1
    rw [hposl n]
  have hcl : ∀ {g : ℕ → ℤ × ℤ}, Planar.EventuallyBelow (F.R ∘ a) g ↔
      Planar.EventuallyBelow (fun n : ℕ => line F a b (-(n : ℤ))) g := fun {g} =>
    Planar.eventuallyBelow_congr_left (fun n => F.adj_grid (ha.2.1 n)) has
      ⟨d + 1, 1, fun n => by
        simp only [Function.comp]
        rw [show ((1 + n : ℕ) : ℤ) = ((1 + n : ℕ) : ℤ) from rfl, hneg (1 + n) (by omega)]
        congr 2; omega⟩
  have hcr : ∀ {g : ℕ → ℤ × ℤ}, Planar.EventuallyBelow g (F.R ∘ b) ↔
      Planar.EventuallyBelow g (fun n : ℕ => line F a b (n : ℤ)) := fun {g} =>
    Planar.eventuallyBelow_congr_right (fun n => F.adj_grid (hb.2.1 n)) hbs
      ⟨d, 0, fun n => by simp only [Function.comp, zero_add]; rw [hposl n]⟩
  have hord : Planar.EventuallyBelow (fun n : ℕ => line F a b (-(n : ℤ)))
      (fun n : ℕ => line F a b (n : ℤ)) := hcr.1 (hcl.1 hab)
  have hdisj : ∀ᶠ n in atTop, F.R (w n) ∉ Set.range (line F a b) :=
    hoff.mono fun n hn => notMem_range_line hn
  rw [Planar.eventually_isRightOf_iff hL hlo hhi hord (fun n => F.adj_grid (hwadj n)) hws hdisj,
    ← hcl, ← hcr]
  rfl

theorem eventually_isRightOf_iff_below (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {a b w : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hw : w ∈ rays ω x)
    (has : Tendsto (fun n => (F.R (a n)).1) atTop atTop)
    (hbs : Tendsto (fun n => (F.R (b n)).1) atTop atTop)
    (hws : Tendsto (fun n => (F.R (w n)).1) atTop atTop) (hab : Below F a b) (hwa : w ≠ a)
    (hwb : w ≠ b) :
    (∀ᶠ j in atTop, Planar.IsRightOf (line F a b) (F.R (w j))) ↔ Below F a w ∧ Below F w b :=
  eventually_isRightOf_iff_below_of hpos hu ha hb hw.2.1 has hbs hws hab
    (by filter_upwards [eventually_gt_atTop (max (Planar.splitIndex w a) (Planar.splitIndex w b))]
          with n hn
        exact eventually_notMem_range hu ha hb hw hwa hwb ⟨by omega, by omega⟩)

/-! ### The upper extreme -/

/-- `g` is the greatest ray of `𝒯_x(S_ρ)` in the end order of the frame: the **upper extreme**. -/
def IsTop (F : Frame) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (ω : Config) (x : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) : Prop :=
  g ∈ directedRays ω (contactArc μ ρ) x ∧
    ∀ h ∈ directedRays ω (contactArc μ ρ) x, h = g ∨ Below F h g

theorem IsTop.unique {x : ℤ × ℤ} {g g' : ℕ → ℤ × ℤ} (hg : IsTop F μ ρ ω x g)
    (hg' : IsTop F μ ρ ω x g') : g = g' := by
  rcases hg.2 g' hg'.1 with h | h
  · exact h.symm
  rcases hg'.2 g hg.1 with h' | h'
  · exact h'
  exact absurd h' (below_asymm h)

/-- **Strict lower sets are relatively open** (by the trapping rule). -/
theorem exists_agree_below {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ}
    {v g : ℕ → ℤ × ℤ} (hv : v ∈ directedRays ω (contactArc μ ρ) x)
    (hg : g ∈ directedRays ω (contactArc μ ρ) x) (hvg : Below F v g) :
    ∃ k, ∀ w ∈ directedRays ω (contactArc μ ρ) x, Agree k w v → Below F w g := by
  obtain ⟨a, ha⟩ := hreg.ray_dn 0 x
  have has := tendsto_fst_of_cone hreg.pos ha.1 (eventually_cone_dn B 0 ha.2)
  have hgs := tendsto_fst_of_mem hreg hg
  have hag : Below F a g := below_of_dn hreg ha hg
  have hva : v ≠ a := fun e => below_irrefl a (e ▸ below_of_dn hreg ha hv)
  have hvg' : v ≠ g := ne_of_below hvg
  have hright := (eventually_isRightOf_iff_below hreg.pos hreg.unique ha.1 hg.1 hv.1 has hgs
    (tendsto_fst_of_mem hreg hv) hag hva hvg').2 ⟨below_of_dn hreg ha hv, hvg⟩
  obtain ⟨k, hk⟩ := (hright.and (eventually_gt_atTop (max (Planar.splitIndex v a)
    (Planar.splitIndex v g)))).exists_forall_of_atTop
  refine ⟨k, fun w hw hwv => ?_⟩
  have hvk : v k ∉ range a ∪ range g :=
    eventually_notMem_range hreg.unique ha.1 hg.1 hv.1 hva hvg'
      ⟨by have := (hk k le_rfl).2; omega, by have := (hk k le_rfl).2; omega⟩
  have hwk : w k ∉ range a ∪ range g := by rw [hwv k le_rfl]; exact hvk
  have hwa : w ≠ a := fun e => by
    subst e; exact hwk (Or.inl ⟨k, rfl⟩)
  have hwg : w ≠ g := fun e => by
    subst e; exact hwk (Or.inr ⟨k, rfl⟩)
  have hwright : ∀ᶠ j in atTop, Planar.IsRightOf (line F a g) (F.R (w j)) := by
    filter_upwards [eventually_ge_atTop k] with j hj
    refine (ray_side_const hreg.unique ha.1 hg.1 hw.1 hwk hj).1 ?_
    rw [hwv k le_rfl]
    exact (hk k le_rfl).1
  exact ((eventually_isRightOf_iff_below hreg.pos hreg.unique ha.1 hg.1 hw.1 has hgs
    (tendsto_fst_of_mem hreg hw) hag hwa hwg).1 hwright).2

/-- **Existence of the upper extreme.** -/
theorem exists_isTop {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) :
    ∃ g, IsTop F μ ρ ω x g := by
  classical
  set K := directedRays ω (contactArc μ ρ) x
  set T : K → Set (ℕ → ℤ × ℤ) := fun g => {h | h ∈ K ∧ (h = g ∨ Below F g h)}
  have hT : ∀ g, IsClosed (T g) := by
    intro g
    refine isClosed_iff_clusterPt.2 fun h hc => ?_
    have hK : h ∈ K := isClosed_iff_clusterPt.1 (isClosed_directedRays hreg x) h
      (hc.mono (principal_mono.2 fun w hw => hw.1))
    refine ⟨hK, ?_⟩
    by_contra hnot
    rw [not_or] at hnot
    have hhg : Below F h g := (below_total hreg hK g.2 hnot.1).resolve_right hnot.2
    obtain ⟨k, hk⟩ := exists_agree_below hreg hK g.2 hhg
    obtain ⟨w, hwk, hw, hwg⟩ := clusterPt_principal_iff.1 hc _ (agree_mem_nhds h k)
    have := hk w hw hwk
    rcases hwg with rfl | hwg
    · exact below_irrefl _ this
    · exact below_asymm hwg this
  obtain ⟨g, hgK, hg⟩ := (isCompact_directedRays hreg x).inter_iInter_nonempty T hT fun u => by
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg⟩ := hreg.ray x
      exact ⟨g, hg, by simp⟩
    | insert i u hi ih =>
      obtain ⟨m, hmK, hm⟩ := ih
      simp only [mem_iInter] at hm
      by_cases hmi : (i : ℕ → ℤ × ℤ) = m ∨ Below F i m
      · refine ⟨m, hmK, ?_⟩
        simp only [Finset.mem_insert, mem_iInter]
        intro j hj'
        rcases hj' with e | hj
        · rw [e]; exact ⟨hmK, hmi.elim (fun e => Or.inl e.symm) Or.inr⟩
        · exact hm j hj
      · rw [not_or] at hmi
        have hmi' : Below F m i := (below_total hreg hmK i.2 (Ne.symm hmi.1)).resolve_right hmi.2
        refine ⟨i, i.2, ?_⟩
        simp only [Finset.mem_insert, mem_iInter]
        intro j hj'
        rcases hj' with e | hj
        · rw [e]; exact ⟨i.2, Or.inl rfl⟩
        · refine ⟨i.2, Or.inr ?_⟩
          rcases (hm j hj).2 with e | hjm
          · rw [← e]; exact hmi'
          · exact below_trans hjm hmi'
  simp only [mem_iInter] at hg
  refine ⟨g, hgK, fun h hh => ?_⟩
  rcases (hg ⟨h, hh⟩).2 with e | e
  · exact Or.inl e.symm
  · exact Or.inr e

/-- The upper extreme `G⁺(x)` of `𝒯_x(S_ρ)` (an arbitrary ray from `x` when there is none). -/
noncomputable def upper (F : Frame) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (ω : Config)
    (x : ℤ × ℤ) : ℕ → ℤ × ℤ := by
  classical
  exact if h : ∃ g, IsTop F μ ρ ω x g then h.choose else fun n => x + ((n : ℤ), 0)

theorem isTop_upper {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) :
    IsTop F μ ρ ω x (upper F μ ρ ω x) := by
  have h := exists_isTop hreg x
  rw [upper, dite_eq_left h]
  exact h.choose_spec

theorem upper_eq {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : IsTop F μ ρ ω x g) : upper F μ ρ ω x = g := by
  have h : ∃ g, IsTop F μ ρ ω x g := ⟨g, hg⟩
  rw [upper, dite_eq_left h]
  exact h.choose_spec.unique hg

/-- **Part (d).** Finite geodesics from `x` to targets directed in `S_ρ` lying on the right of the
line of the upper extreme `g` and a ray `c` of an upper barrier sector converge to `g`. -/
theorem tendsto_of_isTop {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : IsTop F μ ρ ω x g) {n : ℕ} {c : ℕ → ℤ × ℤ}
    (hc : c ∈ directedRays ω (contactArc μ (B.up n)) x) {ι : Type*} {l : Filter ι}
    {z : ι → ℤ × ℤ} (p : ∀ i, grid.Walk x (z i)) (hp : ∀ i, IsGeodesic ω (p i))
    (hz : Tendsto z l cofinite)
    (hzc : ∀ δ > 0, ∀ᶠ i in l,
      F.R (z i) ∈ Planar.slopeCone (F.slope B.ulo - δ) (F.slope B.uhi + δ))
    (hright : ∀ᶠ i in l, Planar.IsRightOf (line F g c) (F.R (z i))) (k : ℕ) :
    ∀ᶠ i in l, Agree k (fun j => (p i).getVert j) g := by
  by_contra hne
  set D := {i | ¬ Agree k (fun j => (p i).getVert j) g}
  have hfreq : ∃ᶠ i in l, i ∈ D := by
    rw [Filter.not_eventually] at hne; exact hne
  set l' := l ⊓ 𝓟 D
  have hl' : l' ≤ l := inf_le_left
  obtain ⟨h, -, hc'⟩ := (isCompact_pathBox x).exists_mapClusterPt_of_frequently
    (l := l') (f := fun i j => (p i).getVert j)
    (by rw [Filter.frequently_inf_principal]; exact hfreq.mono fun i hi =>
      ⟨hi, getVert_mem_pathBox (p i)⟩)
  have hNe : l'.NeBot := by
    rw [← Filter.frequently_true_iff_neBot]
    rw [Filter.frequently_inf_principal]; exact hfreq.mono fun i hi => ⟨hi, trivial⟩
  have hh := mem_directedRays_of_mapClusterPt hreg p hp (hz.mono_left hl')
    (fun δ hδ => (hzc δ hδ).filter_mono hl') hc'
  have hhg : h ≠ g := by
    rintro rfl
    obtain ⟨i, hi1, hi2⟩ := ((frequently_agree_of_mapClusterPt hc' k).and_eventually
      (by rw [Filter.Eventually, Filter.mem_inf_principal]; exact
        Filter.Eventually.of_forall fun i hi => hi :
        ∀ᶠ i in l', i ∈ D)).exists
    exact hi2 hi1
  have hhc : h ≠ c := fun e => notMem_of_up hreg hc (e ▸ hh)
  have hgc : Below F g c := below_of_up hreg hc hg.1
  have hlim := trap_limit (F := F) hreg.unique hg.1.1 hc.1 hh.1 fun k' => by
    obtain ⟨i, hi1, hi2, hi3⟩ := ((frequently_agree_of_mapClusterPt hc' k').and_eventually
      ((eventually_le_length (hz.mono_left hl') p k').and (hright.filter_mono hl'))).exists
    exact ⟨z i, p i, hp i, hi2, hi1, hi3⟩
  rcases hlim with e | e | hr
  · exact hhg e
  · exact hhc e
  · have hcs := tendsto_fst_of_cone hreg.pos hc.1 (eventually_cone_up B n hc.2)
    have := (eventually_isRightOf_iff_below hreg.pos hreg.unique hg.1.1 hc.1 hh.1
      (tendsto_fst_of_mem hreg hg.1) hcs (tendsto_fst_of_mem hreg hh) hgc hhg hhc).1 hr
    rcases hg.2 h hh with e | e
    · exact hhg e
    · exact below_asymm this.1 e

end AhlbergHoffman.R418.Trap
