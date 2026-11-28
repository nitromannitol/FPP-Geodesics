/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Deterministic facts on a selected confined bigeodesic

Label uniqueness, the cone bound, the height and region of the edges of the arms, the number of edges of
an initial segment, and the usable-edge count along an injective arm.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- The label of a Busemann function asymptotically linear to a functional is unique. -/
theorem busemannLinearTo_unique {ω : Config} {g : ℕ → ℤ × ℤ} {ρ ρ' : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo ω g ρ) (h' : BusemannLinearTo ω g ρ') : ρ = ρ' := by
  obtain ⟨B, hB, ht⟩ := h
  obtain ⟨B', hB', ht'⟩ := h'
  have hBB : B = B' := R418.isBusemann_unique hB hB'
  subst hBB
  have hsum := ht.add ht'
  rw [add_zero] at hsum
  have hd : Tendsto (fun y : ℤ × ℤ => |(ρ - ρ') (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) hsum
    show |(ρ - ρ') (toPlane y)| / ‖toPlane y‖ ≤
      |B 0 y - ρ (toPlane y)| / ‖toPlane y‖ + |B 0 y - ρ' (toPlane y)| / ‖toPlane y‖
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have : (ρ - ρ') (toPlane y) = (B 0 y - ρ' (toPlane y)) - (B 0 y - ρ (toPlane y)) := by
      simp
    rw [this]
    exact (abs_sub _ _).trans (add_comm _ _).le
  have key : ∀ a b : ℤ, toPlane (a, b) ≠ 0 → (ρ - ρ') (toPlane (a, b)) = 0 := by
    intro a b hne
    obtain ⟨p, hp⟩ : ∃ p, p = toPlane (a, b) := ⟨_, rfl⟩
    rw [← hp] at hne ⊢
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 hne
    have hy : ∀ n : ℕ, toPlane (n * a, n * b) = (n : ℝ) • p := by
      intro n
      ext i
      fin_cases i <;> simp [toPlane, hp]
    have hinj : Function.Injective fun n : ℕ => ((n : ℤ) * a, (n : ℤ) * b) := by
      intro m n hmn
      simp only [Prod.mk.injEq] at hmn
      have h0 : a ≠ 0 ∨ b ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hne
        rw [hp, hc.1, hc.2]
        ext i; fin_cases i <;> simp [toPlane]
      rcases h0 with h0 | h0
      · exact_mod_cast mul_right_cancel₀ h0 hmn.1
      · exact_mod_cast mul_right_cancel₀ h0 hmn.2
    have ht2 := hd.comp (hinj.tendsto_cofinite.mono_left (by rw [Nat.cofinite_eq_atTop]))
    have hconst : Tendsto (fun _ : ℕ => |(ρ - ρ') p| / ‖p‖) atTop (𝓝 (|(ρ - ρ') p| / ‖p‖)) :=
      tendsto_const_nhds
    have hev : (fun n : ℕ => |(ρ - ρ') p| / ‖p‖) =ᶠ[atTop]
        ((fun y : ℤ × ℤ => |(ρ - ρ') (toPlane y)| / ‖toPlane y‖) ∘
          fun n : ℕ => ((n : ℤ) * a, (n : ℤ) * b)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [Function.comp]
      have := hy n
      rw [this, map_smul, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, abs_of_pos hn']
      field_simp
    have := tendsto_nhds_unique (hconst.congr' hev) ht2
    have h2 : |(ρ - ρ') p| = 0 := by
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · exact absurd h hpn.ne'
    exact abs_eq_zero.1 h2
  have h1 : (ρ - ρ') (toPlane (1, 0)) = 0 := key 1 0 (by
    intro h; have := congrArg (fun v => v 0) h; simp [toPlane] at this)
  have h2 : (ρ - ρ') (toPlane (0, 1)) = 0 := key 0 1 (by
    intro h; have := congrArg (fun v => v 1) h; simp [toPlane] at this)
  ext x
  have hx : x = (x 0) • toPlane (1, 0) + (x 1) • toPlane (0, 1) := by
    ext i; fin_cases i <;> simp [toPlane]
  have : (ρ - ρ') x = 0 := by
    rw [hx, map_add, map_smul, map_smul, h1, h2]; simp
  simpa [sub_eq_zero] using this

section Arm

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- Consecutive vertices of a bigeodesic are adjacent. -/
theorem adj_of_isBigeodesic {ω : Config} {g : ℤ → ℤ × ℤ} (hb : IsBigeodesic ω g) (n : ℤ) :
    grid.Adj (g n) (g (n + 1)) := by
  obtain ⟨hg, -⟩ := hb n
  simpa using hg 0

/-- Consecutive vertices of the upper arm of a bigeodesic are adjacent. -/
theorem adj_upperArm {ω : Config} {g : ℤ → ℤ × ℤ} (hb : IsBigeodesic ω g) (n : ℕ) :
    grid.Adj (upperArm g n) (upperArm g (n + 1)) := by
  have := adj_of_isBigeodesic hb n
  simpa [upperArm] using this

/-- A grid step changes the second chart coordinate by at most one. -/
theorem abs_x2_step_le (J : Chart μ D₀) {u v : ℤ × ℤ} (h : grid.Adj u v) :
    |J.x2 v - J.x2 u| ≤ 1 := by
  have := J.F.adj_grid h
  rw [Planar.squareLattice_adj_iff] at this
  simp only [Chart.x2]
  rw [abs_le]
  omega

/-- Along a path from a point of the horizontal axis, the second chart coordinate after `n` steps is at
most `n` in absolute value. -/
theorem abs_x2_le (J : Chart μ D₀) {π : ℕ → ℤ × ℤ} (hadj : ∀ n, grid.Adj (π n) (π (n + 1)))
    (h0 : J.x2 (π 0) = 0) (n : ℕ) : |J.x2 (π n)| ≤ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have := abs_x2_step_le J (hadj n)
    push_cast
    rw [abs_le] at *
    omega

/-- **Cone bound**: every vertex of a confined bigeodesic through the site `k` satisfies
`s_J |x₁ - k| ≤ |x₂| + H₀`. -/
theorem cone_bound (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) {ω : Config} {k : ℤ}
    {g : ℤ → ℤ × ℤ} (hg : g ∈ confinedBigeodesics J DJ H₀ ω (J.site k)) (n : ℤ) :
    J.s * |((J.x1 (g n) : ℤ) : ℝ) - k| ≤ |((J.x2 (g n) : ℤ) : ℝ)| + H₀ := by
  obtain ⟨-, -, -, hup, hlo, -⟩ := hg
  have key1 : ∀ w, inner ℝ J.F.e₁ (toPlane w - toPlane (J.site k)) = ((J.x1 w : ℤ) : ℝ) - k := by
    intro w
    rw [inner_sub_right, ← J.F.fst_eq, ← J.F.fst_eq]
    have := J.x1_site k
    simp only [Chart.x1] at this ⊢
    rw [this]
  have key2 : ∀ w, inner ℝ J.F.e₂ (toPlane w - toPlane (J.site k)) = ((J.x2 w : ℤ) : ℝ) := by
    intro w
    rw [inner_sub_right, ← J.F.snd_eq, ← J.F.snd_eq]
    have := J.x2_site k
    simp only [Chart.x2] at this ⊢
    rw [this]; simp
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have h := hup m
    simp only [upperCone, upperArm, Set.mem_ofPred_eq, key1, key2] at h
    have := le_abs_self (((J.x2 (g m) : ℤ) : ℝ))
    change J.s * |((J.x1 (g (m : ℤ)) : ℤ) : ℝ) - k| ≤ _
    linarith
  · have h := hlo m
    simp only [lowerCone, lowerArm, Set.mem_ofPred_eq, key1, key2] at h
    have := neg_le_abs (((J.x2 (g (-(m : ℤ))) : ℤ) : ℝ))
    change J.s * |((J.x1 (g (-(m : ℤ))) : ℤ) : ℝ) - k| ≤ _
    linarith

/-- **Region membership**: an edge `{a, b}` of height at most `R` whose endpoints satisfy the cone bound lies
in `A_k(R)`. -/
theorem mem_region_of_cone {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀) {k : ℤ}
    {R : ℕ} {e : Edge} {a b : ℤ × ℤ} (he : (e : Sym2 (ℤ × ℤ)) = s(a, b))
    (ha : S.J.s * |((S.J.x1 a : ℤ) : ℝ) - k| ≤ |((S.J.x2 a : ℤ) : ℝ)| + S.H₀)
    (hb : S.J.s * |((S.J.x1 b : ℤ) : ℝ) - k| ≤ |((S.J.x2 b : ℤ) : ℝ)| + S.H₀)
    (hh : S.height e ≤ R) : e ∈ S.region k R := by
  have hhe : S.height e = max (S.J.x2 a).natAbs (S.J.x2 b).natAbs := by
    unfold PertSetup.height
    rw [he]
    rfl
  refine ⟨hh, fun w hw => ?_⟩
  rw [he] at hw
  have hs := S.J.s_pos
  have aux : ∀ w' : ℤ × ℤ, (S.J.x2 w').natAbs ≤ S.height e →
      S.J.s * |((S.J.x1 w' : ℤ) : ℝ) - k| ≤ |((S.J.x2 w' : ℤ) : ℝ)| + S.H₀ →
      |((S.J.x1 w' : ℤ) : ℝ) - k| ≤ 1 + ((S.height e : ℝ) + S.H₀) / S.J.s := by
    intro w' h1 h2
    have h3 : |((S.J.x2 w' : ℤ) : ℝ)| ≤ (S.height e : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h1
    have : |((S.J.x1 w' : ℤ) : ℝ) - k| ≤ ((S.height e : ℝ) + S.H₀) / S.J.s := by
      rw [le_div_iff₀ hs]; linarith
    linarith
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  · exact aux _ (by rw [hhe]; exact le_max_left _ _) ha
  · exact aux _ (by rw [hhe]; exact le_max_right _ _) hb

/-- Height of an edge `{a, b}`. -/
theorem height_le_of_abs_x2_le {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀)
    {e : Edge} {a b : ℤ × ℤ} (he : (e : Sym2 (ℤ × ℤ)) = s(a, b)) {N : ℕ} (ha : |S.J.x2 a| ≤ N)
    (hb : |S.J.x2 b| ≤ N) : S.height e ≤ N := by
  have hhe : S.height e = max (S.J.x2 a).natAbs (S.J.x2 b).natAbs := by
    unfold PertSetup.height
    rw [he]
    rfl
  rw [hhe]
  refine max_le ?_ ?_
  · rw [Int.abs_eq_natAbs] at ha; exact_mod_cast ha
  · rw [Int.abs_eq_natAbs] at hb; exact_mod_cast hb

end Arm

section Count

variable {π : ℕ → ℤ × ℤ}

/-- The `n`-th edge of the path `π`. -/
def armEdge (π : ℕ → ℤ × ℤ) (hadj : ∀ n, grid.Adj (π n) (π (n + 1))) (n : ℕ) : Edge :=
  ⟨s(π n, π (n + 1)), by simpa using hadj n⟩

theorem sym2_step_injective (hinj : Function.Injective π) :
    Function.Injective fun n : ℕ => (s(π n, π (n + 1)) : Sym2 (ℤ × ℤ)) := by
  intro m n h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · have := hinj h1
    have := hinj h2
    omega

/-- **The number of edges of an initial segment** of an injective nearest-neighbour path. -/
theorem ncard_segEdges (hinj : Function.Injective π) (hadj : ∀ n, grid.Adj (π n) (π (n + 1)))
    (R : ℕ) : (segEdges π R).ncard = R := by
  have h1 : segEdges π R = armEdge π hadj '' (Set.Iio R) := by
    ext e
    simp only [segEdges, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨n, hn, he⟩
      exact ⟨n, hn, Subtype.ext he.symm⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
  have h2 : Function.Injective (armEdge π hadj) := fun m n h =>
    sym2_step_injective hinj (congrArg Subtype.val h)
  rw [h1, Set.ncard_image_of_injective _ h2]
  have h3 : (Set.Iio R) = ↑(Finset.range R) := by ext; simp
  rw [h3, Set.ncard_coe_finset, Finset.card_range]

/-- The walk along `π` of length `n`. -/
def armWalk (π : ℕ → ℤ × ℤ) (hadj : ∀ n, grid.Adj (π n) (π (n + 1))) :
    (n : ℕ) → grid.Walk (π 0) (π n)
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (armWalk π hadj n).concat (hadj n)

theorem armWalk_length (hadj : ∀ n, grid.Adj (π n) (π (n + 1))) (n : ℕ) :
    (armWalk π hadj n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [armWalk, ih]

theorem armWalk_support (hadj : ∀ n, grid.Adj (π n) (π (n + 1))) (n : ℕ) :
    (armWalk π hadj n).support = (List.range (n + 1)).map π := by
  induction n with
  | zero => simp [armWalk]
  | succ n ih =>
    rw [armWalk, SimpleGraph.Walk.support_concat, ih, List.range_succ (n := n + 1)]
    simp

theorem armWalk_edges (hadj : ∀ n, grid.Adj (π n) (π (n + 1))) (n : ℕ) :
    (armWalk π hadj n).edges = (List.range n).map fun i => (s(π i, π (i + 1)) : Sym2 (ℤ × ℤ)) := by
  induction n with
  | zero => simp [armWalk]
  | succ n ih =>
    rw [armWalk, SimpleGraph.Walk.edges_concat, ih, List.range_succ]
    simp

theorem armWalk_isPath (hinj : Function.Injective π) (hadj : ∀ n, grid.Adj (π n) (π (n + 1)))
    (n : ℕ) : (armWalk π hadj n).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, armWalk_support]
  exact List.Nodup.map hinj List.nodup_range

open Classical in
theorem usableCount_eq (ω : Config) (b₀ : ℝ≥0) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    usableCount ω b₀ p =
      p.edges.countP fun s => decide (∃ e : Edge, (e : Sym2 (ℤ × ℤ)) = s ∧ b₀ ≤ ω e) := by
  unfold usableCount
  rw [SimpleGraph.Walk.edges, List.countP_map]
  refine List.countP_congr fun d _ => ?_
  simp only [Function.comp, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨d.edge, d.edge_mem⟩, rfl, h⟩
  · rintro ⟨e, he, h⟩
    have : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext he
    rw [this] at h
    exact h

/-- The usable count along the arm is at most the number of weight-usable edges of its initial segment. -/
theorem usableCount_arm_le (hinj : Function.Injective π) (hadj : ∀ n, grid.Adj (π n) (π (n + 1)))
    (ω : Config) (b₀ : ℝ≥0) (d : ℕ) :
    usableCount ω b₀ (armWalk π hadj d) ≤
      {e | e ∈ segEdges π d ∧ b₀ ≤ ω e}.ncard := by
  classical
  rw [usableCount_eq, armWalk_edges, List.countP_eq_length_filter]
  set l := (List.range d).map fun i => (s(π i, π (i + 1)) : Sym2 (ℤ × ℤ)) with hl
  have hnd : l.Nodup := List.Nodup.map (sym2_step_injective hinj) List.nodup_range
  have hfnd : (l.filter fun s => decide (∃ e : Edge, (e : Sym2 (ℤ × ℤ)) = s ∧ b₀ ≤ ω e)).Nodup :=
    hnd.filter _
  rw [← List.toFinset_card_of_nodup hfnd, ← Set.ncard_coe_finset]
  have hfin : (Subtype.val '' {e : Edge | e ∈ segEdges π d ∧ b₀ ≤ ω e}).Finite := by
    refine ((Set.finite_Iio d).image fun n : ℕ => (s(π n, π (n + 1)) : Sym2 (ℤ × ℤ))).subset ?_
    rintro _ ⟨e, ⟨⟨n, hn, he⟩, -⟩, rfl⟩
    exact ⟨n, hn, he.symm⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_ hfin
  intro s hs
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, hl, List.mem_map, List.mem_range,
    decide_eq_true_eq] at hs
  obtain ⟨⟨n, hn, rfl⟩, e, he, hbe⟩ := hs
  exact ⟨e, ⟨⟨n, hn, he⟩, hbe⟩, he⟩

/-- **Usable count along an arm**: if `ω ∈ U_{n₀}(π 0)` then for `n₀ ≤ d`, at least `d/2` of the first
`d` edges of an injective path are weight-usable. -/
theorem usable_arm (hinj : Function.Injective π) (hadj : ∀ n, grid.Adj (π n) (π (n + 1)))
    {ω : Config} {b₀ : ℝ≥0} {n₀ : ℕ} (hU : ω ∈ usableFrom b₀ n₀ (π 0)) {d : ℕ} (hd : n₀ ≤ d) :
    d ≤ 2 * {e | e ∈ segEdges π d ∧ b₀ ≤ ω e}.ncard := by
  have h := hU _ (armWalk π hadj d) (armWalk_isPath hinj hadj d)
    (by rw [armWalk_length]; exact hd)
  rw [armWalk_length] at h
  exact h.trans (Nat.mul_le_mul_left 2 (usableCount_arm_le hinj hadj ω b₀ d))

end Count

end AhlbergHoffman.Bigeo.Part2
