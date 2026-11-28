/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.BusemannMeasure
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.Shape.Spine
public import AhlbergHoffman.A2.Shape.Geodesics
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# Non-coalescing restricted rays meet in a finite set (DEFL6)

Under positive weights and no ties, restricted (`T_H`) geodesic segments are the unique simple paths of
their cost, so two restricted rays with infinitely many common vertices coalesce. Almost surely on the
joining, the restricted rays from the site `0` of two copies with distinct canonical ends therefore meet in
a finite set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem dl_exists_walkCost_lt_support (ω : Config) (hpos : ∀ e : Edge, 0 < ω e) :
    ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), ¬ p.IsPath →
      ∃ q : grid.Walk u v, (∀ z ∈ q.support, z ∈ p.support) ∧ walkCost ω q < walkCost ω p
  | _, _, .nil, h => absurd SimpleGraph.Walk.IsPath.nil h
  | u, v, .cons (v := w) h p, hn => by
    by_cases hp : p.IsPath
    · have hu : u ∈ p.support := by
        by_contra hu
        exact hn (hp.cons hu)
      have hs := p.take_spec hu
      have hc : walkCost ω (SimpleGraph.Walk.cons h p) =
          (ω ⟨s(u, w), h⟩ + walkCost ω (p.takeUntil u hu)) + walkCost ω (p.dropUntil u hu) := by
        have hp' : walkCost ω p =
            walkCost ω (p.takeUntil u hu) + walkCost ω (p.dropUntil u hu) := by
          conv_lhs => rw [← hs]
          rw [Glue.walkCost_append]
        rw [Glue.walkCost_cons, hp', add_assoc]
      refine ⟨p.dropUntil u hu, fun z hz => ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (p.support_dropUntil_subset_support hu hz)
      · rw [hc]
        have := hpos ⟨s(u, w), h⟩
        exact lt_add_of_pos_left _ (add_pos_of_pos_of_nonneg this (by positivity))
    · obtain ⟨q, hqs, hq⟩ := dl_exists_walkCost_lt_support ω hpos p hp
      refine ⟨.cons h q, fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hqs z hz)
      · rw [Glue.walkCost_cons, Glue.walkCost_cons]
        exact add_lt_add_right hq _

theorem dl_isPath_of_opt {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {H : Set (ℤ × ℤ)} {u v : ℤ × ℤ}
    {p : grid.Walk u v} (hH : ∀ z ∈ p.support, z ∈ H)
    (hp : (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H u v) : p.IsPath := by
  by_contra hn
  obtain ⟨q, hqs, hq⟩ := dl_exists_walkCost_lt_support ω hpos p hn
  have h1 := passageTimeIn_le_walkCost (ω := ω) q (fun z hz => hH z (hqs z hz))
  rw [← hp] at h1
  exact absurd (ENNReal.coe_le_coe.1 h1) (not_le.2 hq)

theorem dl_opt_unique {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q) {H : Set (ℤ × ℤ)} {u v : ℤ × ℤ} {p q : grid.Walk u v}
    (hp : ∀ z ∈ p.support, z ∈ H) (hq : ∀ z ∈ q.support, z ∈ H)
    (hpc : (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H u v)
    (hqc : (walkCost ω q : ℝ≥0∞) = passageTimeIn ω H u v) : p = q := by
  by_contra hpq
  exact hne u v p q (dl_isPath_of_opt hpos hp hpc) (dl_isPath_of_opt hpos hq hqc) hpq
    (ENNReal.coe_inj.1 (hpc.trans hqc.symm))


theorem dl_walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  unfold walkCost
  rw [SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp [SimpleGraph.Dart.edge_symm]

theorem dl_passageTimeIn_symm (ω : Config) (H : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    passageTimeIn ω H x y = passageTimeIn ω H y x := by
  have key : ∀ x y : ℤ × ℤ, passageTimeIn ω H x y ≤ passageTimeIn ω H y x := by
    intro x y
    refine le_iInf₂ fun p hp => ?_
    have h1 := passageTimeIn_le_walkCost (ω := ω) p.reverse (fun z hz => hp z (by simpa using hz))
    rwa [dl_walkCost_reverse] at h1
  exact le_antisymm (key x y) (key y x)

theorem dl_rayIn_injective {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {H : Set (ℤ × ℤ)}
    {g : ℕ → ℤ × ℤ} (hr : IsRayIn ω H g) : Function.Injective g := by
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨hg, hH, hseg⟩ := hr
  have hsupp := Glue.support_raySegment g hg a (b - a)
  have hpath := dl_isPath_of_opt hpos (H := H) (p := raySegment g hg a (b - a))
    (fun z hz => by
      rw [hsupp] at hz
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
      exact hH _) (hseg a (b - a))
  have hnd := hpath.support_nodup
  rw [hsupp] at hnd
  have := (List.nodup_map_iff_inj_on List.nodup_range).1 hnd 0 (by simp) (b - a) (by simp)
    (by simpa [Nat.add_sub_cancel' hlt.le] using hab)
  omega


theorem dl_rays_agree {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q) {H : Set (ℤ × ℤ)} {g h : ℕ → ℤ × ℤ} (hg : IsRayIn ω H g)
    (hh : IsRayIn ω H h) {i0 j0 i j : ℕ} (h0 : g i0 = h j0) (h1 : g i = h j) (hi : i0 + j0 < i) :
    ∀ s, s ≤ i - i0 → g (i0 + s) = h (j0 + s) := by
  have hginj := dl_rayIn_injective hpos hg
  obtain ⟨adg, hHg, hsg⟩ := hg
  obtain ⟨adh, hHh, hsh⟩ := hh
  obtain ⟨n, rfl⟩ : ∃ n, i = i0 + n := ⟨i - i0, by omega⟩
  have hn : n = i0 + n - i0 := by omega
  rw [← hn]
  have hsupg : ∀ z ∈ (raySegment g adg i0 n).support, z ∈ H := by
    intro z hz
    rw [Glue.support_raySegment] at hz
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    exact hHg _
  have hsuph : ∀ a m, ∀ z ∈ (raySegment h adh a m).support, z ∈ H := by
    intro a m z hz
    rw [Glue.support_raySegment] at hz
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    exact hHh _
  rcases lt_trichotomy j j0 with hlt | heq | hgt
  · -- reverse case: impossible by length
    exfalso
    obtain ⟨m, rfl⟩ : ∃ m, j0 = j + m := ⟨j0 - j, by omega⟩
    let p : grid.Walk (g i0) (g (i0 + n)) := raySegment g adg i0 n
    let q : grid.Walk (g i0) (g (i0 + n)) :=
      (raySegment h adh j m).reverse.copy h0.symm h1.symm
    have hpc : (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H (g i0) (g (i0 + n)) := hsg i0 n
    have hqc : (walkCost ω q : ℝ≥0∞) = passageTimeIn ω H (g i0) (g (i0 + n)) := by
      simp only [q, Glue.walkCost_copy, dl_walkCost_reverse]
      rw [hsh j m, h0, h1, dl_passageTimeIn_symm]
    have hqH : ∀ z ∈ q.support, z ∈ H := by
      intro z hz
      simp only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hz
      exact hsuph j m z hz
    have := dl_opt_unique hpos hne hsupg hqH hpc hqc
    have hl := congrArg SimpleGraph.Walk.length this
    simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
      Glue.length_raySegment] at hl
    omega
  · exfalso
    subst heq
    have := hginj (h0.trans h1.symm)
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, j = j0 + m := ⟨j - j0, by omega⟩
    let p : grid.Walk (g i0) (g (i0 + n)) := raySegment g adg i0 n
    let q : grid.Walk (g i0) (g (i0 + n)) := (raySegment h adh j0 m).copy h0.symm h1.symm
    have hpc : (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H (g i0) (g (i0 + n)) := hsg i0 n
    have hqc : (walkCost ω q : ℝ≥0∞) = passageTimeIn ω H (g i0) (g (i0 + n)) := by
      simp only [q, Glue.walkCost_copy]
      rw [hsh j0 m, h0, h1]
    have hqH : ∀ z ∈ q.support, z ∈ H := by
      intro z hz
      simp only [q, SimpleGraph.Walk.support_copy] at hz
      exact hsuph j0 m z hz
    have hpq := dl_opt_unique hpos hne hsupg hqH hpc hqc
    have hl := congrArg SimpleGraph.Walk.length hpq
    simp only [q, SimpleGraph.Walk.length_copy, Glue.length_raySegment] at hl
    subst hl
    have hs := congrArg SimpleGraph.Walk.support hpq
    simp only [q, SimpleGraph.Walk.support_copy, Glue.support_raySegment] at hs
    intro s hs'
    have := (List.map_inj_left.1 hs) s (List.mem_range.2 (by omega))
    exact this


theorem dl_rays_finite_or_coalesce {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q) {H : Set (ℤ × ℤ)} {g h : ℕ → ℤ × ℤ} (hg : IsRayIn ω H g)
    (hh : IsRayIn ω H h) : (range g ∩ range h).Finite ∨ Coalesce g h := by
  by_cases hfin : (range g ∩ range h).Finite
  · exact Or.inl hfin
  right
  have hginj := dl_rayIn_injective hpos hg
  have hne' : (range g ∩ range h).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    exact hfin (hcon ▸ Set.finite_empty)
  obtain ⟨z, hz⟩ := hne'
  obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hz
  have hmeet : ∀ N : ℕ, ∃ i j : ℕ, N < i ∧ g i = h j := by
    intro N
    by_contra hcon
    push Not at hcon
    refine hfin ((Set.finite_Iic N).image g |>.subset ?_)
    rintro w ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    exact ⟨i, hcon i j |> fun h => not_lt.1 (fun hlt => h hlt hj.symm), rfl⟩
  refine ⟨i0, j0, fun k => ?_⟩
  obtain ⟨i, j, hi, hij⟩ := hmeet (i0 + j0 + k)
  have := dl_rays_agree hpos hne hg hh (hi0.trans hj0.symm) hij (by omega) k (by omega)
  exact this

theorem dl_walkCost_congr {ω ω' : Config} {H : Set (ℤ × ℤ)}
    (hagree : ∀ e ∈ edgesIn H, ω e = ω' e) :
    ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), (∀ z ∈ p.support, z ∈ H) → walkCost ω p = walkCost ω' p
  | _, _, .nil, _ => rfl
  | u, v, .cons (v := w) h p, hp => by
    rw [Glue.walkCost_cons, Glue.walkCost_cons,
      dl_walkCost_congr hagree p (fun z hz => hp z (List.mem_cons_of_mem _ hz))]
    congr 1
    refine hagree ⟨s(u, w), h⟩ ?_
    intro x hx
    change x ∈ s(u, w) at hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact hp _ List.mem_cons_self
    · exact hp _ (List.mem_cons_of_mem _ (by simp))

theorem dl_passageTimeIn_congr {ω ω' : Config} {H : Set (ℤ × ℤ)}
    (hagree : ∀ e ∈ edgesIn H, ω e = ω' e) (x y : ℤ × ℤ) :
    passageTimeIn ω H x y = passageTimeIn ω' H x y := by
  unfold passageTimeIn
  refine iInf_congr fun p => iInf_congr_Prop Iff.rfl fun hp => ?_
  rw [dl_walkCost_congr hagree p hp]

theorem dl_isRayIn_congr {ω ω' : Config} {H : Set (ℤ × ℤ)}
    (hagree : ∀ e ∈ edgesIn H, ω e = ω' e) {g : ℕ → ℤ × ℤ} (hg : IsRayIn ω' H g) :
    IsRayIn ω H g := by
  obtain ⟨adg, hH, hs⟩ := hg
  refine ⟨adg, hH, fun i m => ?_⟩
  rw [dl_passageTimeIn_congr hagree, ← hs i m, dl_walkCost_congr hagree]
  intro z hz
  rw [Glue.support_raySegment] at hz
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
  exact hH _

theorem dl_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨b, a, fun k => (hab k).symm⟩

theorem dl_coalesce_trans {f g h : ℕ → ℤ × ℤ} (h1 : Coalesce f g) (h2 : Coalesce g h) :
    Coalesce f h := by
  obtain ⟨a, b, hab⟩ := h1
  obtain ⟨c, d, hcd⟩ := h2
  refine ⟨a + c, d + b, fun k => ?_⟩
  have e1 := hab (c + k)
  have e2 := hcd (b + k)
  rw [show a + c + k = a + (c + k) by ring, e1, show b + (c + k) = c + (b + k) by ring, e2,
    show d + b + k = d + (b + k) by ring]

theorem dl_range_inter_finite {ω ω' : Config} {n t : ℤ × ℤ} (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q)
    (hagree : ∀ e ∈ edgesIn (fwdHalfPlane n t), ω e = ω' e) {Gω Gω' : ℤ × ℤ → ℕ → ℤ × ℤ}
    {R R' : ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRays ω n t Gω R) (hR' : IsRestrictedRays ω' n t Gω' R')
    (hnc : ¬ Coalesce (Gω 0) (Gω' 0)) : (range (R 0) ∩ range (R' 0)).Finite := by
  rcases dl_rays_finite_or_coalesce hpos hne (hR 0).2.1 (dl_isRayIn_congr hagree (hR' 0).2.1) with
    h | h
  · exact h
  · exact absurd (dl_coalesce_trans (dl_coalesce_trans (dl_coalesce_symm (hR 0).2.2.1) h)
      (hR' 0).2.2.1) hnc


theorem dl_measurableSet_agree (n t : ℤ × ℤ) :
    MeasurableSet {q : Config × Config | ∀ e ∈ edgesIn (fwdHalfPlane n t), q.2 e = q.1 e} := by
  have : {q : Config × Config | ∀ e ∈ edgesIn (fwdHalfPlane n t), q.2 e = q.1 e} =
      ⋂ e : Edge, {q : Config × Config | e ∈ edgesIn (fwdHalfPlane n t) → q.2 e = q.1 e} := by
    ext q; simp
  rw [this]
  refine MeasurableSet.iInter fun e => ?_
  by_cases he : e ∈ edgesIn (fwdHalfPlane n t)
  · simp only [he, true_imp_iff]
    exact measurableSet_eq_fun ((measurable_pi_apply e).comp measurable_snd)
      ((measurable_pi_apply e).comp measurable_fst)
  · simp [he]

theorem ae_range_inter_finite (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {n : ℤ × ℤ} (t : ℤ × ℤ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ q ∂(P.compProd κ), ¬ Coalesce (G q.1 0) (G q.2 0) →
      (range (R q.1 0) ∩ range (R q.2 0)).Finite := by
  have hκm : IsMarkovKernel κ := hκ.1
  have hgood : ∀ᵐ ω ∂P, (∀ e : Edge, 0 < ω e) ∧
      (∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
        walkCost ω p ≠ walkCost ω q) ∧ IsRestrictedRays ω n t (G ω) (R ω) := by
    filter_upwards [(Spine.measure_weight_eq_zero_and_ae_pos P hP.ergodic.1 hP.noTies).2,
      ae_walkCost_ne_of_hasNoTies hP.noTies, hR.2.1] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have h1 : ∀ᵐ q ∂(P.compProd κ), (∀ e : Edge, 0 < q.1 e) ∧
      (∀ (u v : ℤ × ℤ) (p q' : grid.Walk u v), p.IsPath → q'.IsPath → p ≠ q' →
        walkCost q.1 p ≠ walkCost q.1 q') ∧ IsRestrictedRays q.1 n t (G q.1) (R q.1) :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [dl_fst_compProd_map P κ]; exact hgood)
  have h2 : ∀ᵐ q ∂(P.compProd κ), IsRestrictedRays q.2 n t (G q.2) (R q.2) :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      rw [hκ.2.2.2.1]; filter_upwards [hR.2.1] with ω h using h)
  have h3 : ∀ᵐ q ∂(P.compProd κ), ∀ e ∈ edgesIn (fwdHalfPlane n t), q.2 e = q.1 e :=
    Measure.ae_compProd_of_ae_ae (dl_measurableSet_agree n t) hκ.2.2.1
  filter_upwards [h1, h2, h3] with q ⟨a, b, c⟩ d e hnc
  exact dl_range_inter_finite a b (fun x hx => (e x hx).symm) c d hnc

end AhlbergHoffman.A2.PartD
