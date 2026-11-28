/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Fast.Sites

/-!
# Trials and connectors at one site

* inclusions of windows, local test boxes, rays and strips in the site region;
* `OK.disjoint_stripReg`: the `N` strips of a site are disjoint;
* `preimage_fastEvent_subset`: a translate of the fast-crossing event is a strip event;
* `OK.trial_of_strip`: a strip success and small holes give the trial requirement (trimming);
* `OK.conn_of_lemma4`: small holes, the connector lemma and the one-sided expansion give a
  connector test.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar

/-! ### Subwalks of lattice paths -/

/-- The walk along the segment `[i, j]` of a lattice path. -/
def subWalk (z : ℕ → ℤ × ℤ) {l : ℕ} (hz : IsLPath z l) (i j : ℕ) (hij : i ≤ j) (hjl : j ≤ l) :
    grid.Walk (z i) (z j) :=
  (walkOfSeq (fun k => z (i + k)) (j - i) fun k hk => hz (i + k) (by omega)).copy
    (show z (i + 0) = z i by rw [Nat.add_zero])
    (show z (i + (j - i)) = z j by rw [Nat.add_sub_cancel' hij])

theorem walkCost_subWalk (ω : Config) (z : ℕ → ℤ × ℤ) {l : ℕ} (hz : IsLPath z l) {i j : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) : (walkCost ω (subWalk z hz i j hij hjl) : ℝ) = segCost ω z i j := by
  rw [subWalk, AhlbergHoffman.Glue.walkCost_copy, walkCost_walkOfSeq]
  unfold segCost
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.sub_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_assoc]

theorem mem_support_subWalk {z : ℕ → ℤ × ℤ} {l : ℕ} {hz : IsLPath z l} {i j : ℕ} {hij : i ≤ j}
    {hjl : j ≤ l} {x : ℤ × ℤ} (hx : x ∈ (subWalk z hz i j hij hjl).support) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ z k = x := by
  rw [subWalk, Walk.support_copy, support_walkOfSeq, List.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  rw [List.mem_range] at hk
  exact ⟨i + k, by omega, by omega, rfl⟩

namespace FP

variable {Θ : FP} {m₀ a ε : ℝ} {M : ℝ≥0} {RU : ℕ}

theorem rc_add_hor (b : ℝ) (p : ℤ × ℤ) (t : ℤ) : rc b (p + (t, 0)) = rc b p - b * t := by
  simp only [rc, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-! ### Inclusions in the site region -/

theorem cen_add (v : ℤ × ℤ) :
    Θ.cen (v + (1, 0)) = Θ.cen v + Θ.σ * Θ.S ∧ Θ.cen (v + (0, 1)) = Θ.cen v + 2 * Θ.σ * Θ.S := by
  simp only [cen, Prod.fst_add, Prod.snd_add]; push_cast; constructor <;> ring

theorem X_add (v : ℤ × ℤ) :
    Θ.X (v + (1, 0)) = Θ.X v + (Θ.n + Θ.d) ∧ Θ.X (v + (0, 1)) = Θ.X v + (Θ.n + Θ.d) := by
  simp only [X, Prod.fst_add, Prod.snd_add]; constructor <;> ring

/-- Standing numerical facts. -/
theorem OK.facts (h : Θ.OK) :
    (1 : ℝ) ≤ Θ.s ∧ (Θ.hw : ℝ) ≤ Θ.s ∧ (Θ.d : ℝ) + 4 * Θ.s + 4 ≤ Θ.n ∧ 12 * (Θ.s : ℝ) ≤ Θ.S ∧
      0 < Θ.A ∧ |Θ.b| ≤ 1 := by
  refine ⟨by exact_mod_cast h.hs, by exact_mod_cast h.hhw, by exact_mod_cast h.hd, h.S_ge, h.hA,
    h.hb⟩

theorem abs_rc_sub_le_two {b : ℝ} (hb : |b| ≤ 1) {y y' : ℤ × ℤ} {c : ℕ} (h1 : |y.1 - y'.1| ≤ c)
    (h2 : |y.2 - y'.2| ≤ c) : |rc b y - rc b y'| ≤ 2 * c := by
  have a1 := abs_cast_le_of_abs_le h1
  have a2 := abs_cast_le_of_abs_le h2
  have := abs_rc_sub_le hb y y'
  linarith

/-- A point near a window of site `v` (or of a forward neighbour) lies in the site region. -/
theorem OK.mem_reg (h : Θ.OK) {v y : ℤ × ℤ} {ξ : ℤ} {c : ℝ}
    (hx1 : (Θ.X v : ℝ) ≤ ξ) (hx2 : (ξ : ℝ) ≤ Θ.X v + Θ.n + Θ.d) (hc : |c - Θ.cen v| ≤ 2 * Θ.S)
    (hy1 : |((y.1 - ξ : ℤ) : ℝ)| ≤ 3 * Θ.s) (hy2 : |rc Θ.b y - c| ≤ Θ.S / 4 + 6 * Θ.s) :
    y ∈ Θ.reg v := by
  obtain ⟨hs, -, hd, hS, hA, -⟩ := h.facts
  have hn : (0 : ℝ) ≤ Θ.n := by positivity
  rw [abs_le] at hy1
  push_cast at hy1
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have := abs_sub_le (rc Θ.b y) c (Θ.cen v)
  linarith

theorem OK.supBall_winS (h : Θ.OK) (hRU : RU ≤ Θ.hw) {v p y : ℤ × ℤ} (hp : p ∈ Θ.winS v)
    (hy : y ∈ supBall p RU) : y ∈ Θ.reg v := by
  obtain ⟨hs, hhw, hd, hS, hA, hb⟩ := h.facts
  rw [mem_supBall] at hy
  obtain ⟨hp1, hp2⟩ := hp
  have hr := abs_rc_sub_le_two hb hy.1 hy.2
  have hRU' : (RU : ℝ) ≤ Θ.hw := by exact_mod_cast hRU
  have hnd : (0 : ℝ) ≤ Θ.n + Θ.d := by positivity
  have hc0 : |Θ.cen v - Θ.cen v| ≤ 2 * Θ.S := by simp; linarith [h.S_pos]
  refine h.mem_reg (ξ := Θ.X v) (c := Θ.cen v) le_rfl (by linarith) hc0 ?_ ?_
  · have a1 := abs_cast_le_of_abs_le hy.1
    have a2 := abs_cast_le_of_abs_le hp1
    have e : ((y.1 - Θ.X v : ℤ) : ℝ) = ((y.1 - p.1 : ℤ) : ℝ) + ((p.1 - Θ.X v : ℤ) : ℝ) := by
      push_cast; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  · have := abs_sub_le (rc Θ.b y) (rc Θ.b p) (Θ.cen v); linarith

theorem OK.supBall_winE (h : Θ.OK) (hRU : RU ≤ Θ.hw) {v p y : ℤ × ℤ} (hp : p ∈ Θ.winE v)
    (hy : y ∈ supBall p RU) : y ∈ Θ.reg v := by
  obtain ⟨hs, hhw, hd, hS, hA, hb⟩ := h.facts
  rw [mem_supBall] at hy
  obtain ⟨hp1, hp2⟩ := hp
  have hr := abs_rc_sub_le_two hb hy.1 hy.2
  have hRU' : (RU : ℝ) ≤ Θ.hw := by exact_mod_cast hRU
  have hn0 : (0 : ℝ) ≤ Θ.n := by positivity
  have hd0 : (0 : ℝ) ≤ Θ.d := by positivity
  have hc0 : |Θ.cen v - Θ.cen v| ≤ 2 * Θ.S := by simp; linarith [h.S_pos]
  refine h.mem_reg (ξ := Θ.X v + Θ.n) (c := Θ.cen v) (by push_cast; linarith)
    (by push_cast; linarith) hc0 ?_ ?_
  · have a1 := abs_cast_le_of_abs_le hy.1
    have a2 := abs_cast_le_of_abs_le hp1
    have e : ((y.1 - (Θ.X v + Θ.n) : ℤ) : ℝ) = ((y.1 - p.1 : ℤ) : ℝ) +
        ((p.1 - (Θ.X v + Θ.n) : ℤ) : ℝ) := by push_cast; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  · have := abs_sub_le (rc Θ.b y) (rc Θ.b p) (Θ.cen v); linarith

theorem OK.supBall_winS_next (h : Θ.OK) (hRU : RU ≤ Θ.hw) {v v' p y : ℤ × ℤ}
    (hv' : v' = v + (1, 0) ∨ v' = v + (0, 1)) (hp : p ∈ Θ.winS v') (hy : y ∈ supBall p RU) :
    y ∈ Θ.reg v := by
  obtain ⟨hs, hhw, hd, hS, hA, hb⟩ := h.facts
  rw [mem_supBall] at hy
  obtain ⟨hp1, hp2⟩ := hp
  have hr := abs_rc_sub_le_two hb hy.1 hy.2
  have hRU' : (RU : ℝ) ≤ Θ.hw := by exact_mod_cast hRU
  have hX : Θ.X v' = Θ.X v + (Θ.n + Θ.d) := by
    rcases hv' with rfl | rfl
    · exact (X_add v).1
    · exact (X_add v).2
  have hc : |Θ.cen v' - Θ.cen v| ≤ 2 * Θ.S := by
    have hσ := h.abs_σ
    have hSp := h.S_pos
    rcases hv' with rfl | rfl
    · rw [(cen_add (Θ := Θ) v).1, add_sub_cancel_left, abs_mul, hσ, abs_of_pos hSp]; linarith
    · rw [(cen_add (Θ := Θ) v).2, add_sub_cancel_left, abs_mul, abs_mul, hσ, abs_of_pos hSp]; norm_num
  have hnd : (0 : ℝ) ≤ Θ.n + Θ.d := by positivity
  refine h.mem_reg (ξ := Θ.X v') (c := Θ.cen v') (by rw [hX]; push_cast; linarith)
    (by rw [hX]; push_cast; linarith) hc ?_ ?_
  · have a1 := abs_cast_le_of_abs_le hy.1
    have a2 := abs_cast_le_of_abs_le hp1
    have e : ((y.1 - Θ.X v' : ℤ) : ℝ) = ((y.1 - p.1 : ℤ) : ℝ) + ((p.1 - Θ.X v' : ℤ) : ℝ) := by
      push_cast; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  · have := abs_sub_le (rc Θ.b y) (rc Θ.b p) (Θ.cen v'); linarith

/-- Rays from window points stay in the site region. -/
theorem OK.ray_mem_reg (h : Θ.OK) {v p : ℤ × ℤ} (hp : p ∈ Θ.winS v ∨ p ∈ Θ.winE v) {t : ℕ}
    (ht : t ≤ 2 * Θ.hw) : p + ((t : ℤ), 0) ∈ Θ.reg v := by
  obtain ⟨hs, hhw, hd, hS, hA, hb⟩ := h.facts
  have hr : |rc Θ.b (p + ((t : ℤ), 0)) - rc Θ.b p| ≤ 2 * Θ.hw := by
    rw [rc_add_hor, sub_sub_cancel_left, abs_neg, abs_mul]
    have : ((t : ℤ) : ℝ) ≤ 2 * Θ.hw := by push_cast; exact_mod_cast ht
    have h0 : (0 : ℝ) ≤ ((t : ℤ) : ℝ) := by positivity
    rw [abs_of_nonneg h0]; nlinarith [abs_nonneg Θ.b]
  have ht' : ((t : ℤ) : ℝ) ≤ 2 * Θ.hw := by push_cast; exact_mod_cast ht
  have h0 : (0 : ℝ) ≤ ((t : ℤ) : ℝ) := by positivity
  have hnd : (0 : ℝ) ≤ Θ.n + Θ.d := by positivity
  have hn0 : (0 : ℝ) ≤ Θ.n := by positivity
  have hd0 : (0 : ℝ) ≤ Θ.d := by positivity
  have hc0 : |Θ.cen v - Θ.cen v| ≤ 2 * Θ.S := by simp; linarith [h.S_pos]
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · refine h.mem_reg (ξ := Θ.X v) (c := Θ.cen v) le_rfl (by linarith) hc0 ?_ ?_
    · have a2 := abs_cast_le_of_abs_le hp1
      have e : (((p + ((t : ℤ), 0)).1 - Θ.X v : ℤ) : ℝ) = ((p.1 - Θ.X v : ℤ) : ℝ) + t := by
        simp only [Prod.fst_add]; push_cast; ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ))]
      push_cast at ht'; linarith
    · have := abs_sub_le (rc Θ.b (p + ((t : ℤ), 0))) (rc Θ.b p) (Θ.cen v); linarith
  · refine h.mem_reg (ξ := Θ.X v + Θ.n) (c := Θ.cen v) (by push_cast; linarith)
      (by push_cast; linarith) hc0 ?_ ?_
    · have a2 := abs_cast_le_of_abs_le hp1
      have e : (((p + ((t : ℤ), 0)).1 - (Θ.X v + Θ.n) : ℤ) : ℝ) =
          ((p.1 - (Θ.X v + Θ.n) : ℤ) : ℝ) + t := by
        simp only [Prod.fst_add]; push_cast; ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ))]
      push_cast at ht'; linarith
    · have := abs_sub_le (rc Θ.b (p + ((t : ℤ), 0))) (rc Θ.b p) (Θ.cen v); linarith

theorem abs_off_le {k : ℕ} (hk : k < Θ.N) (hW : 0 ≤ Θ.W) :
    |Θ.off k| ≤ (Θ.N - 1) * (3 * Θ.W) := by
  unfold off
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * Θ.W)]
  gcongr
  have : (k : ℝ) + 1 ≤ Θ.N := by exact_mod_cast hk
  rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ k by positivity]

theorem rc_anchor (v : ℤ × ℤ) (k : ℕ) :
    Θ.cen v + Θ.off k - 1 < rc Θ.b (Θ.anchor v k) ∧ rc Θ.b (Θ.anchor v k) ≤ Θ.cen v + Θ.off k := by
  simp only [anchor, rc]
  have h1 := Int.floor_le (Θ.b * Θ.X v + Θ.cen v + Θ.off k)
  have h2 := Int.lt_floor_add_one (Θ.b * Θ.X v + Θ.cen v + Θ.off k)
  constructor <;> linarith

/-- A strip of site `v` lies in the transverse band `S/4` about the site centre. -/
theorem OK.rc_strip (h : Θ.OK) {v y : ℤ × ℤ} {k : ℕ} (hk : k < Θ.N)
    (hy : |rc Θ.b y - rc Θ.b (Θ.anchor v k)| ≤ Θ.R * Θ.s) : |rc Θ.b y - Θ.cen v| ≤ Θ.S / 4 := by
  have hW := h.W_pos
  have ho := abs_off_le hk hW.le
  obtain ⟨a1, a2⟩ := rc_anchor (Θ := Θ) v k
  have hs1 : (1 : ℝ) ≤ Θ.s := by exact_mod_cast h.hs
  have hR := h.hR
  have e : Θ.S / 4 = Θ.N * (3 * Θ.W) := by unfold S; ring
  have hRs : Θ.R * Θ.s + 1 ≤ 3 * Θ.W := by unfold W; nlinarith
  rw [abs_le] at hy ho ⊢
  constructor <;> nlinarith

theorem OK.stripReg_subset (h : Θ.OK) {v : ℤ × ℤ} {k : ℕ} (hk : k < Θ.N) :
    Θ.stripReg (Θ.anchor v k) ⊆ Θ.reg v := by
  rintro y ⟨h1, h2, h3⟩
  have hc := h.rc_strip hk h3
  have hA := h.hA
  have hn : (0 : ℝ) ≤ Θ.n := by positivity
  simp only [anchor] at h1 h2
  push_cast at h1 h2
  refine ⟨by nlinarith, by nlinarith, by linarith [h.S_pos]⟩

theorem OK.disjoint_stripReg (h : Θ.OK) {v : ℤ × ℤ} {k k' : ℕ} (hkk : k ≠ k') : Disjoint (Θ.stripReg (Θ.anchor v k)) (Θ.stripReg (Θ.anchor v k')) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, -, h3⟩ ⟨-, -, h3'⟩
  obtain ⟨a1, a2⟩ := rc_anchor (Θ := Θ) v k
  obtain ⟨b1, b2⟩ := rc_anchor (Θ := Θ) v k'
  have hW := h.W_pos
  have hs1 : (1 : ℝ) ≤ Θ.s := by exact_mod_cast h.hs
  have hR := h.hR
  have hsep : 6 * Θ.W ≤ |Θ.off k - Θ.off k'| := by
    have e : Θ.off k - Θ.off k' = 2 * ((k : ℝ) - k') * (3 * Θ.W) := by unfold off; ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Θ.W)]
    have : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
      rcases lt_or_gt_of_ne hkk with hl | hl
      · have hl' : (k : ℝ) < k' := by exact_mod_cast hl
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 hl')]
        have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hl
        linarith
      · have hl' : (k' : ℝ) < k := by exact_mod_cast hl
        rw [abs_of_pos (sub_pos.2 hl')]
        have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hl
        linarith
    norm_num; nlinarith
  have hRs : 2 * (Θ.R * Θ.s) + 2 < 6 * Θ.W := by unfold W; nlinarith
  rw [abs_le] at h3 h3'
  rw [le_abs] at hsep
  rcases hsep with hsep | hsep <;> linarith

/-! ### Translates of the event (4.4) -/

theorem rc_add (b : ℝ) (y τ : ℤ × ℤ) : rc b (y + τ) = rc b y + rc b τ := by
  simp only [rc, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- The translate by `τ` of the fast-crossing event is the strip event anchored at `τ`. -/
theorem preimage_fastEvent_subset (τ : ℤ × ℤ) :
    (fun ω : Config => ω ∘ edgeShift τ) ⁻¹' fastEvent m₀ a Θ.b Θ.A Θ.R ε Θ.s Θ.n ⊆
      Θ.stripEv m₀ a ε τ := by
  rintro ω ⟨z, l, hz, h0, hl, hreg, hcost⟩
  have hz' : IsLPath (fun k => z k + τ) l := by
    intro k hk
    have := (grid_adj_add_iff τ).2 (hz k hk)
    exact this
  have hc := segCost_comp_edgeShift ω τ (fun k => z k + τ) (i := 0) (l := l)
    (fun k hk => by simpa using hz' k hk)
  simp only [zero_add, add_sub_cancel_right] at hc
  refine ⟨fun k => z k + τ, l, hz', ?_, ?_, fun k hk => ?_, ?_⟩
  · simp [h0]
  · simp [hl, add_comm]
  · obtain ⟨a1, a2, a3⟩ := hreg k hk
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, add_sub_cancel_right]; exact a1
    · simp only [Prod.fst_add, add_sub_cancel_right]; exact a2
    · rw [rc_add, add_sub_cancel_right]; exact a3
  · rw [← hc]
    have e : linZ m₀ a Θ.b (z l + τ) - linZ m₀ a Θ.b (z 0 + τ) =
        linZ m₀ a Θ.b (z l) - linZ m₀ a Θ.b (z 0) := by
      simp only [linZ, Prod.fst_add, Prod.snd_add]; push_cast; ring
    rw [e]; exact hcost

/-! ### The trial requirement from a strip success -/

/-- **The trial requirement**: on small holes, a successful strip trial, trimmed to its first and
last usable vertices, satisfies the trial requirement. -/
theorem OK.trial_of_strip (h : Θ.OK) {h₀ : ℕ} (hRU : RU = 2 * h₀ + 1)
    (hhw : 2 * h₀ + 1 ≤ Θ.hw) (hspan : 4 * h₀ + 2 < Θ.n)
    (hlip : (|m₀| + 2 * |a|) * (2 * h₀ + 1) * 2 ≤ ε * Θ.s / 4)
    {v : ℤ × ℤ} {k : ℕ} (hk : k < Θ.N) {ω : Config}
    (hst : ω ∈ Θ.stripEv m₀ a ε (Θ.anchor v k))
    (hsm : ∀ y ∈ Θ.reg v, SmallAt (badSet M ω) h₀ y) :
    ω ∈ Θ.trial m₀ a ε M RU v := by
  obtain ⟨hs, hhw', hd, hS, hA, hb⟩ := h.facts
  obtain ⟨z, l, hz, h0, hl, hreg, hcost⟩ := hst
  have hreg' : ∀ k' ≤ l, z k' ∈ Θ.reg v := fun k' hk' => h.stripReg_subset hk (hreg k' hk')
  -- the path meets `𝒞`
  have hC : ∃ k' ≤ l, z k' ∈ usableSet (badSet M ω) := by
    by_contra hne
    push Not at hne
    have := (near_of_forall_notMem hz (hsm _ (hreg' 0 (Nat.zero_le _))) hne l le_rfl).1
    rw [hl, h0] at this
    simp only [anchor] at this
    have e : Θ.X v + Θ.n - Θ.X v = (Θ.n : ℤ) := by ring
    rw [e, abs_of_nonneg (by positivity)] at this
    omega
  obtain ⟨i, j, hij, hjl, hiC, hjC, hi1, hi2, hj1, hj2⟩ := exists_trim hz
    (hsm _ (hreg' 0 (Nat.zero_le _))) (hsm _ (hreg' l le_rfl)) hC
  have hhw'' : 2 * (h₀ : ℤ) + 1 ≤ Θ.hw := by exact_mod_cast hhw
  -- the strip band of the endpoints
  have hb0 := h.rc_strip hk (hreg 0 (Nat.zero_le _)).2.2
  have hbl := h.rc_strip hk (hreg l le_rfl).2.2
  have hw2 : ((2 * h₀ + 1 : ℕ) : ℝ) ≤ Θ.hw := by exact_mod_cast hhw
  push_cast at hw2
  refine ⟨z i, z j, subWalk z hz i j hij hjl, fun x hx => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨k', -, hk', rfl⟩ := mem_support_subWalk hx
    exact hreg' k' (by omega)
  · rw [h0] at hi1; simp only [anchor] at hi1; omega
  · have := abs_rc_sub_le_two (c := 2 * h₀ + 1) hb (y := z i) (y' := z 0) (by exact_mod_cast hi1)
      (by exact_mod_cast hi2)
    push_cast at this
    have t := abs_sub_le (rc Θ.b (z i)) (rc Θ.b (z 0)) (Θ.cen v)
    linarith
  · rw [hl] at hj1; simp only [anchor] at hj1; omega
  · have := abs_rc_sub_le_two (c := 2 * h₀ + 1) hb (y := z j) (y' := z l) (by exact_mod_cast hj1)
      (by exact_mod_cast hj2)
    push_cast at this
    have t := abs_sub_le (rc Θ.b (z j)) (rc Θ.b (z l)) (Θ.cen v)
    linarith
  · refine uTest_of_mem_usableSet (by omega) hiC fun t ht => hsm _ ?_
    refine h.ray_mem_reg (Or.inl ⟨?_, ?_⟩) (by omega)
    · rw [h0] at hi1; simp only [anchor] at hi1; omega
    · have := abs_rc_sub_le_two (c := 2 * h₀ + 1) hb (y := z i) (y' := z 0)
        (by exact_mod_cast hi1) (by exact_mod_cast hi2)
      push_cast at this
      have t := abs_sub_le (rc Θ.b (z i)) (rc Θ.b (z 0)) (Θ.cen v)
      linarith
  · refine uTest_of_mem_usableSet (by omega) hjC fun t ht => hsm _ ?_
    refine h.ray_mem_reg (Or.inr ⟨?_, ?_⟩) (by omega)
    · rw [hl] at hj1; simp only [anchor] at hj1; omega
    · have := abs_rc_sub_le_two (c := 2 * h₀ + 1) hb (y := z j) (y' := z l)
        (by exact_mod_cast hj1) (by exact_mod_cast hj2)
      push_cast at this
      have t := abs_sub_le (rc Θ.b (z j)) (rc Θ.b (z l)) (Θ.cen v)
      linarith
  · rw [walkCost_subWalk]
    have hmono : segCost ω z i j ≤ segCost ω z 0 l := segCost_mono (Nat.zero_le _) hjl
    have l1 := abs_linZ_sub_le m₀ a Θ.b hb (z 0) (z i) (c := ((2 * h₀ + 1 : ℕ) : ℝ))
      (abs_cast_le_of_abs_le (by exact_mod_cast hi1))
      (abs_cast_le_of_abs_le (by exact_mod_cast hi2))
    have l2 := abs_linZ_sub_le m₀ a Θ.b hb (z j) (z l) (c := ((2 * h₀ + 1 : ℕ) : ℝ))
      (abs_cast_le_of_abs_le (by rw [abs_sub_comm]; exact_mod_cast hj1))
      (abs_cast_le_of_abs_le (by rw [abs_sub_comm]; exact_mod_cast hj2))
    push_cast at l1 l2
    rw [abs_le] at l1 l2
    linarith [l1.1, l1.2, l2.1, l2.2]

end FP

end AhlbergHoffman.R413
