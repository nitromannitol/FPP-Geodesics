/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Side

/-!
# The `trap` lemma, parts (a) and (b): local limits and compactness

The regular event (`Trap.Regular`): positive weights, unique finite geodesics, and rays directed in
`S_ρ` and in every barrier sector at every root.

* `isDirectedIn_of_approx`: a ray from `x` approximated by geodesic walks to remote targets in
  slightly wider cones is directed in `S_ρ` (use successively closer barriers);
* `mem_directedRays_of_mapClusterPt` (part (a)): local limits of `Geo(x, zₙ)`, for targets
  directed in `S_ρ`, are directed in `S_ρ`;
* `isCompact_directedRays` (part (b)): `𝒯_x(S_ρ)` is compact (and nonempty on the regular event);
* `eventually_cone_of_isDirectedIn`: every ray directed in `S_ρ`, in particular every ray of
  `𝒯_x(S_ρ)`, ends in every slightly wider cone (the uniform
  assertion of (b) along each ray).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Trap

variable {ω : Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame}

/-- **The regular event** for barrier supports `B`: positive weights, unique finite
geodesics, and directed rays at every root, in `S_ρ` and in every barrier sector. -/
structure Regular (B : Barriers μ ρ F) (ω : Config) : Prop where
  pos : ∀ e : Edge, 0 < ω e
  unique : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p
  ray_up : ∀ n x, (directedRays ω (contactArc μ (B.up n)) x).Nonempty
  ray_dn : ∀ n x, (directedRays ω (contactArc μ (B.dn n)) x).Nonempty
  ray : ∀ x, (directedRays ω (contactArc μ ρ) x).Nonempty

theorem Regular.flip {B : Barriers μ ρ F} (h : Regular B ω) : Regular B.flip ω :=
  ⟨h.pos, h.unique, h.ray_dn, h.ray_up, h.ray⟩

/-! ### Cones -/

theorem eventually_cone_of_isDirectedIn (B : Barriers μ ρ F) {g : ℕ → ℤ × ℤ}
    (hg : IsDirectedIn (contactArc μ ρ) g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.R (g n) ∈ Planar.slopeCone (F.slope B.ulo - δ) (F.slope B.uhi + δ) :=
  F.eventually_mem_slopeCone (fun u hu => ⟨B.inS u hu, by linarith [(B.slope_mem u hu).1],
    by linarith [(B.slope_mem u hu).2]⟩) hg

theorem eventually_cone_dn (B : Barriers μ ρ F) (m : ℕ) {a : ℕ → ℤ × ℤ}
    (ha : IsDirectedIn (contactArc μ (B.dn m)) a) :
    ∀ᶠ n in atTop, F.R (a n) ∈ Planar.slopeCone (B.dnA m) (B.dnB m) :=
  F.eventually_mem_slopeCone (B.dn_slope m) ha

theorem eventually_cone_up (B : Barriers μ ρ F) (n : ℕ) {b : ℕ → ℤ × ℤ}
    (hb : IsDirectedIn (contactArc μ (B.up n)) b) :
    ∀ᶠ k in atTop, F.R (b k) ∈ Planar.slopeCone (B.upA n) (B.upB n) :=
  F.eventually_mem_slopeCone (B.up_slope n) hb

/-- Remote points of a cone have large first coordinate. -/
theorem eventually_fst_ge {ι : Type*} {l : Filter ι} {f : ι → ℤ × ℤ}
    (hf : Tendsto f l cofinite) {a b : ℝ} (hc : ∀ᶠ i in l, f i ∈ Planar.slopeCone a b) (M : ℤ) :
    ∀ᶠ i in l, M ≤ (f i).1 := by
  filter_upwards [hc, hf.eventually (Planar.finite_slopeCone_inter a b M).compl_mem_cofinite]
    with i hi hfin
  by_contra hlt
  exact hfin ⟨hi, by omega⟩

/-- Remote lattice points have large `ℓ¹` norm. -/
theorem eventually_abs_add_abs_ge {ι : Type*} {l : Filter ι} {f : ι → ℤ × ℤ}
    (hf : Tendsto f l cofinite) (R : ℤ) : ∀ᶠ i in l, R ≤ |(f i).1| + |(f i).2| := by
  have hfin : {z : ℤ × ℤ | |z.1| + |z.2| < R}.Finite := by
    refine ((Set.finite_Icc (-R) R).prod (Set.finite_Icc (-R) R)).subset fun z hz => ?_
    simp only [mem_ofPred_eq] at hz
    simp only [mem_prod, mem_Icc]
    have h1 := abs_nonneg z.1
    have h2 := abs_nonneg z.2
    have h3 := le_abs_self z.1
    have h4 := neg_abs_le z.1
    have h5 := le_abs_self z.2
    have h6 := neg_abs_le z.2
    omega
  filter_upwards [hf.eventually hfin.compl_mem_cofinite] with i hi
  simpa using hi

theorem tendsto_cofinite_of_mem_rays (hpos : ∀ e : Edge, 0 < ω e) {x : ℤ × ℤ}
    {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω x) : Tendsto h atTop cofinite := by
  have := (isRay_injective_of_pos hpos hh.2).tendsto_cofinite
  rwa [Nat.cofinite_eq_atTop] at this

theorem tendsto_R_cofinite {ι : Type*} {l : Filter ι} {f : ι → ℤ × ℤ}
    (hf : Tendsto f l cofinite) : Tendsto (fun i => F.R (f i)) l cofinite :=
  F.injective.tendsto_cofinite.comp hf

/-! ### Part (a) -/

/-- **Directedness of trapped limits.** A ray from `x` approximated by geodesic walks to remote
targets in every slightly wider cone is directed in `S_ρ`. -/
theorem isDirectedIn_of_approx {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ}
    {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω x)
    (happrox : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ M : ℤ, ∃ (z : ℤ × ℤ) (p : grid.Walk x z),
      IsGeodesic ω p ∧ k ≤ p.length ∧ (∀ i ≤ k, p.getVert i = h i) ∧ M ≤ (F.R z).1 ∧
      F.R z ∈ Planar.slopeCone (F.slope B.ulo - δ) (F.slope B.uhi + δ)) :
    IsDirectedIn (contactArc μ ρ) h := by
  have hesc := tendsto_cofinite_of_mem_rays hreg.pos hh
  refine F.isDirectedIn_of_slopeCone B.supp B.ulo_mem B.uhi_mem (B.inS _ B.ulo_mem)
    (B.inS _ B.uhi_mem) B.slope_mem hesc fun δ hδ => ?_
  obtain ⟨m, hm⟩ := (B.dn_close δ hδ).exists
  obtain ⟨n, hn⟩ := (B.up_close δ hδ).exists
  obtain ⟨a, ha⟩ := hreg.ray_dn m x
  obtain ⟨b, hb⟩ := hreg.ray_up n x
  have hac := eventually_cone_dn B m ha.2
  have hbc := eventually_cone_up B n hb.2
  have h23 : B.dnB m < B.upA n := B.dnB_lt_upA m n
  obtain ⟨⟨R₀, hR₀⟩, ⟨R₁, hR₁⟩, hLR⟩ := barrier_sides (F := F) hreg.pos hreg.unique ha.1 hb.1 h23 hac hbc
  set lo := F.slope B.ulo
  set hi := F.slope B.uhi
  have hlohi : lo ≤ hi := B.slope_ulo_le_uhi
  have hdn := B.dn_lt m
  have hup := B.up_gt n
  set δ' := min (lo - B.dnB m) (B.upA n - hi) / 2 with hδ'def
  have hδ' : 0 < δ' := by
    rw [hδ'def]
    exact half_pos (lt_min (by linarith) (by linarith))
  have hδ'1 : δ' < lo - B.dnB m := by
    have := min_le_left (lo - B.dnB m) (B.upA n - hi); linarith
  have hδ'2 : δ' < B.upA n - hi := by
    have := min_le_right (lo - B.dnB m) (B.upA n - hi); linarith
  have hlim := trap_limit (F := F) hreg.unique ha.1 hb.1 hh fun k => by
    obtain ⟨z, p, hp, hl, hph, hM, hz⟩ := happrox k δ' hδ' R₀
    refine ⟨z, p, hp, hl, hph, hR₀ _ hM ?_ ?_⟩
    · obtain ⟨h0, h1, -⟩ := hz
      have h0' : (0 : ℝ) < (F.R z).1 := by exact_mod_cast h0
      nlinarith
    · obtain ⟨h0, -, h2⟩ := hz
      have h0' : (0 : ℝ) < (F.R z).1 := by exact_mod_cast h0
      nlinarith
  have hcone : Planar.slopeCone (B.dnA m) (B.upB n) ⊆ Planar.slopeCone (lo - δ) (hi + δ) :=
    slopeCone_mono hm.le hn.le
  rcases hlim with rfl | rfl | hright
  · exact hac.mono fun k hk => slopeCone_mono hm.le (by linarith) hk
  · exact hbc.mono fun k hk => slopeCone_mono (by linarith) hn.le hk
  · filter_upwards [hright, eventually_abs_add_abs_ge (tendsto_R_cofinite (F := F) hesc) R₁]
      with j hj hfar
    by_contra hnot
    exact hLR _ ⟨hR₁ _ hfar fun hc => hnot (hcone hc), hj⟩

/-- A walk to a remote target is long. -/
theorem le_length_of_not_mem_pathBox {x z : ℤ × ℤ} (p : grid.Walk x z) {k : ℕ}
    (hz : ¬ (|z.1 - x.1| ≤ k ∧ |z.2 - x.2| ≤ k)) : k ≤ p.length := by
  by_contra hlt
  have := getVert_mem_pathBox p p.length (mem_univ _)
  simp only [SimpleGraph.Walk.getVert_length, mem_ofPred_eq] at this
  exact hz ⟨this.1.trans (by exact_mod_cast (not_le.1 hlt).le),
    this.2.trans (by exact_mod_cast (not_le.1 hlt).le)⟩

theorem eventually_le_length {ι : Type*} {l : Filter ι} {x : ℤ × ℤ} {z : ι → ℤ × ℤ}
    (hz : Tendsto z l cofinite) (p : ∀ i, grid.Walk x (z i)) (k : ℕ) :
    ∀ᶠ i in l, k ≤ (p i).length := by
  have hfin : {y : ℤ × ℤ | |y.1 - x.1| ≤ k ∧ |y.2 - x.2| ≤ k}.Finite := by
    refine ((Set.finite_Icc (x.1 - k) (x.1 + k)).prod
      (Set.finite_Icc (x.2 - k) (x.2 + k))).subset fun y hy => ?_
    simp only [mem_ofPred_eq, abs_le] at hy
    simp only [mem_prod, mem_Icc]
    omega
  filter_upwards [hz.eventually hfin.compl_mem_cofinite] with i hi
  exact le_length_of_not_mem_pathBox (p i) hi

/-- **Part (a).** Local limits of geodesics `Geo(x, zᵢ)` to targets `zᵢ → ∞` that end in every
slightly wider cone (in particular, targets directed in `S_ρ`) are rays from `x` directed in
`S_ρ`. -/
theorem mem_directedRays_of_mapClusterPt {B : Barriers μ ρ F} (hreg : Regular B ω)
    {x : ℤ × ℤ} {ι : Type*} {l : Filter ι} {z : ι → ℤ × ℤ} (p : ∀ i, grid.Walk x (z i))
    (hp : ∀ i, IsGeodesic ω (p i)) (hz : Tendsto z l cofinite)
    (hzc : ∀ δ > 0, ∀ᶠ i in l,
      F.R (z i) ∈ Planar.slopeCone (F.slope B.ulo - δ) (F.slope B.uhi + δ))
    {h : ℕ → ℤ × ℤ} (hc : MapClusterPt h l fun i => (p i).getVert) :
    h ∈ directedRays ω (contactArc μ ρ) x := by
  have happrox : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ M : ℤ, ∃ (w : ℤ × ℤ) (q : grid.Walk x w),
      IsGeodesic ω q ∧ k ≤ q.length ∧ (∀ i ≤ k, q.getVert i = h i) ∧ M ≤ (F.R w).1 ∧
      F.R w ∈ Planar.slopeCone (F.slope B.ulo - δ) (F.slope B.uhi + δ) := by
    intro k δ hδ M
    obtain ⟨i, ⟨hagree, hlen, hM⟩, hcone⟩ := ((frequently_agree_of_mapClusterPt hc k).and_eventually
      ((eventually_le_length hz p k).and (eventually_fst_ge (tendsto_R_cofinite (F := F) hz)
        (hzc δ hδ) M))).and_eventually (hzc δ hδ) |>.exists
    exact ⟨z i, p i, hp i, hlen, hagree, hM, hcone⟩
  have hh : h ∈ rays ω x := mem_rays_of_approx fun k => by
    obtain ⟨w, q, hq, hl, hqh, -⟩ := happrox k 1 one_pos 0
    exact ⟨w, q, hq, hl, hqh⟩
  exact ⟨hh, isDirectedIn_of_approx hreg hh happrox⟩

/-- `𝒯_x(S_ρ)` is closed under local limits. -/
theorem mem_directedRays_of_approx {B : Barriers μ ρ F} (hreg : Regular B ω) {x : ℤ × ℤ}
    {h : ℕ → ℤ × ℤ} (happrox : ∀ k, ∃ g ∈ directedRays ω (contactArc μ ρ) x, Agree k g h) :
    h ∈ directedRays ω (contactArc μ ρ) x := by
  have hh : h ∈ rays ω x := mem_rays_of_approx_rays fun k => by
    obtain ⟨g, hg, hgh⟩ := happrox k
    exact ⟨g, hg.1, hgh⟩
  refine ⟨hh, isDirectedIn_of_approx hreg hh fun k δ hδ M => ?_⟩
  obtain ⟨g, hg, hgh⟩ := happrox k
  have hcone := eventually_cone_of_isDirectedIn B hg.2 hδ
  have hesc := tendsto_cofinite_of_mem_rays hreg.pos hg.1
  obtain ⟨j, hjk, hjM, hjc⟩ := ((eventually_ge_atTop k).and
    ((eventually_fst_ge (tendsto_R_cofinite (F := F) hesc) hcone M).and hcone)).exists
  obtain ⟨q, hq, hql, hqg⟩ := exists_walk_of_ray hg.1 j
  exact ⟨g j, q, hq, hql.symm ▸ hjk, fun i hi => (hqg i (hi.trans hjk)).trans (hgh i hi), hjM, hjc⟩

/-- **Part (b): compactness.** -/
theorem isClosed_directedRays {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) :
    IsClosed (directedRays ω (contactArc μ ρ) x) := by
  refine isClosed_iff_clusterPt.2 fun h hc => mem_directedRays_of_approx hreg fun k => ?_
  obtain ⟨g, hgk, hg⟩ := clusterPt_principal_iff.1 hc _ (agree_mem_nhds h k)
  exact ⟨g, hg, hgk⟩

theorem isCompact_directedRays {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) :
    IsCompact (directedRays ω (contactArc μ ρ) x) :=
  (isCompact_pathBox x).of_isClosed_subset (isClosed_directedRays hreg x)
    fun _ hg => mem_pathBox_of_mem_rays hg.1

end AhlbergHoffman.R418.Trap
