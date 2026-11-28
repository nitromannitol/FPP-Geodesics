/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Stability.Consistency

/-!
# The `stability` lemma: raising an edge off the extreme

`upper_raise`: if the weight of a single edge `e` that is not an edge of `G⁺(x)` is increased, and
both environments are regular, the upper extreme from `x` does not change.

* `G⁺(x)` stays a geodesic ray (`mem_rays_raise`), so a different new extreme `h` is above it;
* if `h` uses `e`, every prefix of `h` after `e` was already minimizing (`mem_rays_of_raise_uses`):
  `h` was an old `S_ρ` ray, contradicting old extremality;
* if `h` avoids `e`, part (d) of the `trap` lemma in the old environment makes the old geodesics to
  the vertices of `h` follow `G⁺(x)` past both endpoints of `e`; they avoid `e`, so they stay
  minimizing after the increase and are the new prefixes of `h`: `h = G⁺(x)`.

`upper_raise_finset`: finitely many successive increases.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.R418.Trap

open Exist (wt)

variable {ω ω' : Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame}

/-! ### Costs under an increase -/

theorem passageTime_le_sum (ω : Config) {g : ℕ → ℤ × ℤ} (hadj : ∀ k, grid.Adj (g k) (g (k + 1)))
    (i n : ℕ) : (passageTime ω (g i) (g (i + n)) : ℝ) ≤
      ∑ k ∈ Finset.range n, wt ω (g (i + k)) (g (i + k + 1)) := by
  have h1 : (passageTime ω (g i) (g (i + n)) : ℝ) ≤ walkCost ω (raySegment g hadj i n) := by
    exact_mod_cast Glue.passageTime_le ω _
  rw [Exist.walkCost_raySegment] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  simp [wt, hadj (i + k)]

theorem walkCost_mono (hle : ∀ f, ω f ≤ ω' f) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p ≤ walkCost ω' p := by
  unfold walkCost
  induction p.darts with
  | nil => simp
  | cons d l ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (hle _) ih

theorem passageTime_mono (hle : ∀ f, ω f ≤ ω' f) (u v : ℤ × ℤ) :
    passageTime ω u v ≤ passageTime ω' u v := by
  have := Exist.nonempty_walk u v
  exact le_ciInf fun p => (Glue.passageTime_le ω p).trans (walkCost_mono hle p)

theorem walkCost_raise {e : Edge} (heq : ∀ f, f ≠ e → ω' f = ω f) :
    ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), (walkCost ω' p : ℝ) =
      walkCost ω p + ((ω' e : ℝ) - ω e) * (p.edges.count (e : Sym2 (ℤ × ℤ)))
  | _, _, .nil => by simp [walkCost]
  | u, v, .cons (v := w) h q => by
    rw [Glue.walkCost_cons, Glue.walkCost_cons, NNReal.coe_add, NNReal.coe_add,
      walkCost_raise heq q, SimpleGraph.Walk.edges_cons, List.count_cons]
    by_cases hs : s(u, w) = (e : Sym2 (ℤ × ℤ))
    · have he : (⟨s(u, w), h⟩ : Edge) = e := Subtype.ext hs
      rw [he]
      simp only [hs, beq_self_eq_true, ite_true]
      push_cast
      ring
    · have he : (⟨s(u, w), h⟩ : Edge) ≠ e := fun h' => hs (congrArg Subtype.val h')
      rw [heq _ he]
      have : (s(u, w) == (e : Sym2 (ℤ × ℤ))) = false := by simpa using hs
      simp only [this]
      push_cast
      ring

theorem walkCost_raise_eq {e : Edge} (heq : ∀ f, f ≠ e → ω' f = ω f) {u v : ℤ × ℤ}
    (p : grid.Walk u v) (hp : (e : Sym2 (ℤ × ℤ)) ∉ p.edges) : walkCost ω' p = walkCost ω p := by
  have := walkCost_raise heq p
  rw [List.count_eq_zero_of_not_mem hp] at this
  exact_mod_cast (by simpa using this)

theorem walkCost_raise_le {e : Edge} (heq : ∀ f, f ≠ e → ω' f = ω f) (hle : ω e ≤ ω' e)
    {u v : ℤ × ℤ} (p : grid.Walk u v) (hp : p.IsPath) :
    (walkCost ω' p : ℝ) ≤ walkCost ω p + ((ω' e : ℝ) - ω e) := by
  rw [walkCost_raise heq p]
  have hc : p.edges.count (e : Sym2 (ℤ × ℤ)) ≤ 1 :=
    List.nodup_iff_count_le_one.1 hp.edges_nodup _
  have hd : (0 : ℝ) ≤ (ω' e : ℝ) - ω e := sub_nonneg.2 (by exact_mod_cast hle)
  have : ((p.edges.count (e : Sym2 (ℤ × ℤ)) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hc
  nlinarith

theorem wt_raise {e : Edge} (heq : ∀ f, f ≠ e → ω' f = ω f) {a b : ℤ × ℤ}
    (hab : s(a, b) ≠ (e : Sym2 (ℤ × ℤ))) : wt ω' a b = wt ω a b := by
  by_cases h : grid.Adj a b
  · simp only [wt, h, dite_true]
    rw [heq _ fun h' => hab (congrArg Subtype.val h')]
  · simp [wt, h]

theorem wt_raise_eq {e : Edge} {a b : ℤ × ℤ}
    (hadj : grid.Adj a b) (hab : s(a, b) = (e : Sym2 (ℤ × ℤ))) :
    wt ω' a b = wt ω a b + ((ω' e : ℝ) - ω e) := by
  have he : (⟨s(a, b), hadj⟩ : Edge) = e := Subtype.ext hab
  simp only [wt, hadj, dite_true, he]
  ring

/-! ### The old extreme stays a ray -/

theorem mem_rays_raise {e : Edge} (hle : ∀ f, ω f ≤ ω' f) (heq : ∀ f, f ≠ e → ω' f = ω f)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    (he : ∀ k, s(g k, g (k + 1)) ≠ (e : Sym2 (ℤ × ℤ))) : g ∈ rays ω' x := by
  obtain ⟨hg0, hr⟩ := hg
  rw [Exist.isRay_iff] at hr
  refine ⟨hg0, (Exist.isRay_iff ω' g).2 ⟨hr.1, fun i n => le_antisymm ?_ ?_⟩⟩
  · exact passageTime_le_sum ω' hr.1 i n
  · have h1 : ∑ k ∈ Finset.range n, wt ω' (g (i + k)) (g (i + k + 1)) =
        ∑ k ∈ Finset.range n, wt ω (g (i + k)) (g (i + k + 1)) :=
      Finset.sum_congr rfl fun k _ => wt_raise heq (he (i + k))
    rw [h1, ← hr.2 i n]
    exact_mod_cast passageTime_mono hle _ _

/-- **A new ray through the raised edge was an old ray.** -/
theorem mem_rays_of_raise_uses {e : Edge} (hle : ∀ f, ω f ≤ ω' f)
    (heq : ∀ f, f ≠ e → ω' f = ω f) (hpos : ∀ f : Edge, 0 < ω f)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) (hpos' : ∀ f : Edge, 0 < ω' f)
    {x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω' x) {k : ℕ}
    (hk : s(h k, h (k + 1)) = (e : Sym2 (ℤ × ℤ))) : h ∈ rays ω x := by
  obtain ⟨hh0, hr⟩ := hh
  have hinj := isRay_injective_of_pos hpos' hr
  rw [Exist.isRay_iff] at hr
  have hd := hle e
  -- the sums along `h` in the two environments
  have hsum : ∀ m, k + 1 ≤ m → ∑ t ∈ Finset.range m, wt ω (h t) (h (t + 1)) =
      ∑ t ∈ Finset.range m, wt ω' (h t) (h (t + 1)) - ((ω' e : ℝ) - ω e) := by
    intro m hm
    have hsplit : ∀ t ∈ Finset.range m, wt ω' (h t) (h (t + 1)) =
        wt ω (h t) (h (t + 1)) + if t = k then ((ω' e : ℝ) - ω e) else 0 := by
      intro t _
      by_cases htk : t = k
      · subst htk; rw [ite_eq_left rfl, wt_raise_eq (ω := ω) (ω' := ω') (hr.1 t) hk]
      · rw [ite_eq_right htk, add_zero, wt_raise heq]
        intro hs
        rw [← hk] at hs
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact htk (hinj h1)
        · have := hinj h1; have := hinj h2; omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range m),
      ite_eq_left (Finset.mem_range.2 (by omega))]
    ring
  -- prefixes after the raised edge are old geodesics
  have hlong : ∀ m, k + 1 ≤ m →
      (passageTime ω (h 0) (h m) : ℝ) = ∑ t ∈ Finset.range m, wt ω (h t) (h (t + 1)) := by
    intro m hm
    refine le_antisymm (by simpa using passageTime_le_sum ω hr.1 0 m) ?_
    obtain ⟨q, hq, -⟩ := hu (h 0) (h m)
    have hqp := Glue.isPath_of_isGeodesic hpos hq
    have h1 := walkCost_raise_le heq hd q hqp
    have h2 : (passageTime ω' (h 0) (h m) : ℝ) ≤ walkCost ω' q := by
      exact_mod_cast Glue.passageTime_le ω' q
    have h3 := hr.2 0 m
    simp only [zero_add] at h3
    rw [hsum m hm, ← h3]
    unfold IsGeodesic at hq
    rw [hq] at h1
    linarith
  refine ⟨hh0, isRay_of_sums hr.1 fun m => ?_⟩
  by_cases hm : k + 1 ≤ m
  · exact hlong m hm
  · -- shorter prefixes, from the triangle inequality
    refine le_antisymm (by simpa using passageTime_le_sum ω hr.1 0 m) ?_
    have hK := hlong (k + 1) le_rfl
    have htri := Shape.passageTime_triangle ω (h 0) (h m) (h (k + 1))
    have htri' : (passageTime ω (h 0) (h (k + 1)) : ℝ) ≤
        passageTime ω (h 0) (h m) + passageTime ω (h m) (h (k + 1)) := by exact_mod_cast htri
    have hseg := passageTime_le_sum ω hr.1 m (k + 1 - m)
    rw [show m + (k + 1 - m) = k + 1 by omega] at hseg
    have hsplit : ∑ t ∈ Finset.range (k + 1), wt ω (h t) (h (t + 1)) =
        ∑ t ∈ Finset.range m, wt ω (h t) (h (t + 1)) +
          ∑ t ∈ Finset.range (k + 1 - m), wt ω (h (m + t)) (h (m + t + 1)) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ k + 1),
        Finset.sum_Ico_eq_sum_range]
    linarith

/-! ### Finite geodesics and edges -/

theorem exists_getVert_of_mem_edges {u v : ℤ × ℤ} (p : grid.Walk u v) {s : Sym2 (ℤ × ℤ)}
    (hs : s ∈ p.edges) : ∃ t < p.length, s(p.getVert t, p.getVert (t + 1)) = s := by
  rw [SimpleGraph.Walk.edges, List.mem_map] at hs
  obtain ⟨d, hd, rfl⟩ := hs
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
  refine ⟨t, by rwa [SimpleGraph.Walk.length_darts] at ht, ?_⟩
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

/-- The index at which a geodesic from `x` visits `w` is the length of the geodesic to `w`. -/
theorem index_eq_length (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x z w : ℤ × ℤ} {p : grid.Walk x z} (hp : IsGeodesic ω p) {q : grid.Walk x w}
    (hq : IsGeodesic ω q) {t : ℕ} (ht : t ≤ p.length) (hw : p.getVert t = w) : t = q.length := by
  have h1 : IsGeodesic ω ((p.take t).copy rfl hw) := by
    have := isGeodesic_take hp t
    unfold IsGeodesic at this ⊢
    rw [Glue.walkCost_copy, this, hw]
  have := (hu x w).unique h1 hq
  have hl := congrArg SimpleGraph.Walk.length this
  simpa [SimpleGraph.Walk.take_length, min_eq_left ht] using hl

/-! ### Stability under raising one edge -/

/-- **Stability**: raising the weight of one edge off `G⁺(x)` does not change
`G⁺(x)`, provided both environments are regular. -/
theorem upper_raise {B : Barriers μ ρ F} (hreg : Regular B ω) (hreg' : Regular B ω') {e : Edge}
    (hle : ∀ f, ω f ≤ ω' f) (heq : ∀ f, f ≠ e → ω' f = ω f) (x : ℤ × ℤ)
    (he : ∀ k, s(upper F μ ρ ω x k, upper F μ ρ ω x (k + 1)) ≠ (e : Sym2 (ℤ × ℤ))) :
    upper F μ ρ ω' x = upper F μ ρ ω x := by
  set g := upper F μ ρ ω x with hgdef
  have hg := isTop_upper hreg x
  rw [← hgdef] at hg
  have hg' : g ∈ directedRays ω' (contactArc μ ρ) x :=
    ⟨mem_rays_raise hle heq hg.1.1 he, hg.1.2⟩
  have hh := isTop_upper hreg' x
  set h := upper F μ ρ ω' x
  by_contra hne
  have hgh : Below F g h := (hh.2 g hg').resolve_left fun e' => hne e'.symm
  by_cases huse : ∃ k, s(h k, h (k + 1)) = (e : Sym2 (ℤ × ℤ))
  · -- the new extreme uses `e`: it was an old ray above `g`
    obtain ⟨k, hk⟩ := huse
    have hold : h ∈ directedRays ω (contactArc μ ρ) x :=
      ⟨mem_rays_of_raise_uses hle heq hreg.pos hreg.unique hreg'.pos hh.1.1 hk, hh.1.2⟩
    rcases hg.2 h hold with e' | e'
    · exact hne e'
    · exact below_asymm hgh e'
  simp only [not_exists] at huse
  -- the new extreme avoids `e`: old geodesics to its vertices converge to `g`
  obtain ⟨c, hc⟩ := hreg.ray_up 0 x
  have hhc : Below F h c :=
    below_of_up_of hreg hc (F.isRay_comp (Glue.isRay_planar hreg'.pos hh.1.1.2)) hh.1.2
  have hgc : Below F g c := below_of_up hreg hc hg.1
  have hcs := tendsto_fst_of_cone hreg.pos hc.1 (eventually_cone_up B 0 hc.2)
  have hδ : 0 < (B.upA 0 - F.slope B.uhi) / 2 := half_pos (by linarith [B.up_gt 0])
  have hoff : ∀ᶠ i in atTop, h i ∉ range g ∪ range c := by
    filter_upwards [eventually_gt_atTop (Planar.splitIndex h g),
      eventually_notMem_range_of_cones (tendsto_cofinite_of_mem_rays hreg'.pos hh.1.1)
        (by linarith [B.up_gt 0] : F.slope B.uhi + (B.upA 0 - F.slope B.uhi) / 2 < B.upA 0)
        (eventually_cone_of_isDirectedIn B hh.1.2 hδ) (eventually_cone_up B 0 hc.2)]
      with i hi h2
    rintro (⟨m, hm⟩ | h3)
    · exact (Glue.treeLike_of_mem_rays hreg'.unique hh.1.1 hg'.1).ne_of_lt_left
        (hh.1.1.1.trans hg'.1.1.symm) hne hi hm.symm
    · exact h2 h3
  have hright := (eventually_isRightOf_iff_below_of (F := F) hreg.pos hreg.unique hg.1.1 hc.1
    hh.1.1.2.1 (tendsto_fst_of_mem hreg hg.1) hcs
    (tendsto_fst_of_cone hreg'.pos hh.1.1 (eventually_cone_of_isDirectedIn B hh.1.2 one_pos))
    hgc hoff).2 ⟨hgh, hhc⟩
  choose p hp _ using fun i => hreg.unique x (h i)
  have hconv := tendsto_of_isTop hreg hg hc p hp (tendsto_cofinite_of_mem_rays hreg'.pos hh.1.1)
    (fun δ hδ => eventually_cone_of_isDirectedIn B hh.1.2 hδ) hright
  -- the endpoints of `e`
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (e : Sym2 (ℤ × ℤ))
  change s(u, v) = (e : Sym2 (ℤ × ℤ)) at huv
  obtain ⟨qu, hqu, -⟩ := hreg.unique x u
  obtain ⟨qv, hqv, -⟩ := hreg.unique x v
  set L := max qu.length qv.length + 1
  -- late old geodesics avoid `e` and are new geodesics
  have hnew : ∀ i, Agree L (fun j => (p i).getVert j) g → ∀ t ≤ i, (p i).getVert t = h t := by
    intro i hi
    have havoid : (e : Sym2 (ℤ × ℤ)) ∉ (p i).edges := by
      intro hmem
      obtain ⟨t, htl, ht⟩ := exists_getVert_of_mem_edges (p i) hmem
      rw [← huv] at ht
      have hidx : ∀ {a : ℤ × ℤ} {r : ℕ}, r ≤ (p i).length → (p i).getVert r = a → a = u ∨ a = v →
          r < L := by
        intro a r hr hra ha
        rcases ha with rfl | rfl
        · have := index_eq_length hreg.unique (hp i) hqu hr hra
          omega
        · have := index_eq_length hreg.unique (hp i) hqv hr hra
          omega
      rcases Sym2.eq_iff.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ht1 := hidx htl.le h1 (Or.inl rfl)
        have ht2 := hidx htl h2 (Or.inr rfl)
        apply he t
        rw [← hi t (by omega), ← hi (t + 1) (by omega), ← huv]
        exact ht
      · have ht1 := hidx htl.le h1 (Or.inr rfl)
        have ht2 := hidx htl h2 (Or.inl rfl)
        apply he t
        rw [← hi t (by omega), ← hi (t + 1) (by omega), ← huv]
        exact ht
    have hgeo' : IsGeodesic ω' (p i) := by
      refine le_antisymm ?_ (Glue.passageTime_le ω' _)
      rw [walkCost_raise_eq heq _ havoid, hp i]
      exact passageTime_mono hle _ _
    obtain ⟨hl, hph⟩ := walk_eq_ray_of_getVert_eq hreg'.unique hgeo' hh.1.1 le_rfl
      (SimpleGraph.Walk.getVert_length _)
    exact fun t ht => hph t (by omega)
  apply hne
  funext k
  obtain ⟨i, hik, hiL, hik'⟩ := ((eventually_ge_atTop k).and ((hconv L).and (hconv k))).exists
  exact (hnew i hiL k hik).symm.trans (hik' k le_rfl)

/-- The configuration equal to `ω'` on `A` and to `ω` elsewhere. -/
noncomputable def mix (ω ω' : Config) (A : Finset Edge) : Config := fun f =>
  if f ∈ A then ω' f else ω f

/-- **Finitely many successive increases**: raising the weights of finitely many
edges off `G⁺(x)` does not change `G⁺(x)`, provided every intermediate environment is regular. -/
theorem upper_raise_finset {B : Barriers μ ρ F} (E : Finset Edge) (x : ℤ × ℤ) :
    ∀ {ω ω' : Config}, (∀ f, ω f ≤ ω' f) → (∀ f, f ∉ E → ω' f = ω f) →
      (∀ A ⊆ E, Regular B (mix ω ω' A)) →
      (∀ k, ∀ f ∈ E, s(upper F μ ρ ω x k, upper F μ ρ ω x (k + 1)) ≠ (f : Sym2 (ℤ × ℤ))) →
      upper F μ ρ ω' x = upper F μ ρ ω x := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro ω ω' _ heq _ _
    have : ω' = ω := funext fun f => heq f (Finset.notMem_empty f)
    rw [this]
  | insert e E he ih =>
    intro ω ω' hle heq hreg hoff
    set ω₁ := mix ω ω' E
    have hmix : ∀ A ⊆ E, mix ω ω₁ A = mix ω ω' A := by
      intro A hA
      funext f
      simp only [mix, ω₁]
      by_cases hf : f ∈ A
      · simp [hf, hA hf]
      · simp [hf]
    have h1 : upper F μ ρ ω₁ x = upper F μ ρ ω x := by
      refine ih (fun f => ?_) (fun f hf => by simp [ω₁, mix, hf]) (fun A hA => ?_)
        (fun k f hf => hoff k f (Finset.mem_insert_of_mem hf))
      · simp only [ω₁, mix]; split_ifs <;> simp [hle f]
      · rw [hmix A hA]; exact hreg A (hA.trans (Finset.subset_insert _ _))
    have hω' : mix ω ω' (insert e E) = ω' := by
      funext f
      simp only [mix]
      split_ifs with hf
      · rfl
      · exact (heq f hf).symm
    have hreg₁ : Regular B ω₁ := hreg E (Finset.subset_insert _ _)
    have hreg' : Regular B ω' := hω' ▸ hreg (insert e E) le_rfl
    rw [← h1]
    refine upper_raise (e := e) hreg₁ hreg' (fun f => ?_) (fun f hf => ?_) x (fun k => ?_)
    · simp only [ω₁, mix]; split_ifs <;> simp [hle f]
    · simp only [ω₁, mix]
      split_ifs with hfE
      · rfl
      · exact heq f (by simp [hf, hfE])
    · rw [h1]; exact hoff k e (Finset.mem_insert_self _ _)

end AhlbergHoffman.R418.Trap
