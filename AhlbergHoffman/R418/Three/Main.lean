/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Three.Planar
public import AhlbergHoffman.R418.Trap
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# The `three` lemma: three disjoint selected rays

For the upper extremes `G = Trap.upper F μ ρ` of a frame (the lower extremes are those of the
flipped frame):

* `exists_pairEv`: if coalescence fails with
  positive probability, there are deterministic `j₁ < j₂` such that with positive probability the
  selected rays from the base points `(0, j₁)`, `(0, j₂)` are disjoint and stay in `{s > 0}` after
  their start. Take two disjoint selected rays, their last visits to a line `{s = N}` (whose
  suffixes are selected rays by consistency), and translate;
* `exists_tripleEv`: by Poincaré
  recurrence for the transverse translation, a far translate of the pair event occurs jointly with
  it with positive probability; of the four rays, three are pairwise disjoint because coalescence
  classes are consecutive in the starting order (`Three.exists_meet_of_between`).

The recurrence theorem replaces an ergodic theorem; no ergodicity is needed here.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Three

open Trap

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {P : Measure Config} {ω : Config}

/-- Two paths are disjoint. -/
def Disj (g h : ℕ → ℤ × ℤ) : Prop := ∀ i j, g i ≠ h j

/-- After its start, the path stays in `{s > N}`. -/
def Stay (F : Frame) (N : ℤ) (g : ℕ → ℤ × ℤ) : Prop := ∀ i, 1 ≤ i → N < (F.R (g i)).1

/-- The lattice point with frame coordinates `(s, t)`. -/
def base (F : Frame) (s t : ℤ) : ℤ × ℤ := F.R.symm (s, t)

theorem R_base (F : Frame) (s t : ℤ) : F.R (base F s t) = (s, t) := by simp [base]

theorem base_add (F : Frame) (s t s' t' : ℤ) :
    base F s t + base F s' t' = base F (s + s') (t + t') := by
  simp only [base, ← map_add, Prod.mk_add_mk]

/-- The pair event: the selected rays from `(0, j₁)` and `(0, j₂)` are disjoint and stay in
`{s > 0}`. -/
def pairEv (F : Frame) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (j₁ j₂ : ℤ) : Set Config :=
  {ω | Disj (upper F μ ρ ω (base F 0 j₁)) (upper F μ ρ ω (base F 0 j₂)) ∧
    Stay F 0 (upper F μ ρ ω (base F 0 j₁)) ∧ Stay F 0 (upper F μ ρ ω (base F 0 j₂))}

/-- The triple event: the selected rays from `(0, a)`, `(0, b)`, `(0, c)` are pairwise disjoint and
stay in `{s > 0}`. -/
def tripleEv (F : Frame) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (a b c : ℤ) : Set Config :=
  {ω | Disj (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω (base F 0 b)) ∧
    Disj (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω (base F 0 c)) ∧
    Disj (upper F μ ρ ω (base F 0 b)) (upper F μ ρ ω (base F 0 c)) ∧
    Stay F 0 (upper F μ ρ ω (base F 0 a)) ∧ Stay F 0 (upper F μ ρ ω (base F 0 b)) ∧
    Stay F 0 (upper F μ ρ ω (base F 0 c))}

/-! ### Null-measurability -/

section Measurability

variable [IsProbabilityMeasure P] {B : Barriers μ ρ F} (hreg : ∀ᵐ ω ∂P, Regular B ω)
include hreg

theorem nullMeasurableSet_upper_pred (x : ℤ × ℤ) (i : ℕ) (p : ℤ × ℤ → Prop) :
    NullMeasurableSet {ω | p (upper F μ ρ ω x i)} P := by
  have : {ω | p (upper F μ ρ ω x i)} = ⋃ v : {v : ℤ × ℤ // p v}, {ω | upper F μ ρ ω x i = v} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩
  rw [this]
  exact NullMeasurableSet.iUnion fun v => nullMeasurableSet_upper_eq hreg x i v

theorem nullMeasurableSet_upper_rel (x y : ℤ × ℤ) (i j : ℕ) (r : ℤ × ℤ → ℤ × ℤ → Prop) :
    NullMeasurableSet {ω | r (upper F μ ρ ω x i) (upper F μ ρ ω y j)} P := by
  have : {ω | r (upper F μ ρ ω x i) (upper F μ ρ ω y j)} =
      ⋃ v : ℤ × ℤ, {ω | upper F μ ρ ω x i = v} ∩ {ω | r v (upper F μ ρ ω y j)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨v, hv, h⟩ => hv ▸ h⟩
  rw [this]
  exact NullMeasurableSet.iUnion fun v =>
    (nullMeasurableSet_upper_eq hreg x i v).inter (nullMeasurableSet_upper_pred hreg y j _)

theorem nullMeasurableSet_disj (x y : ℤ × ℤ) :
    NullMeasurableSet {ω | Disj (upper F μ ρ ω x) (upper F μ ρ ω y)} P := by
  have : {ω | Disj (upper F μ ρ ω x) (upper F μ ρ ω y)} =
      ⋂ i, ⋂ j, {ω | upper F μ ρ ω x i ≠ upper F μ ρ ω y j} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, Disj]
  rw [this]
  exact NullMeasurableSet.iInter fun i => NullMeasurableSet.iInter fun j =>
    nullMeasurableSet_upper_rel hreg x y i j _

theorem nullMeasurableSet_stay (N : ℤ) (x : ℤ × ℤ) :
    NullMeasurableSet {ω | Stay F N (upper F μ ρ ω x)} P := by
  have : {ω | Stay F N (upper F μ ρ ω x)} =
      ⋂ i, {ω | 1 ≤ i → N < (F.R (upper F μ ρ ω x i)).1} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, Stay]
  rw [this]
  exact NullMeasurableSet.iInter fun i =>
    nullMeasurableSet_upper_pred hreg x i (fun v => 1 ≤ i → N < (F.R v).1)

theorem nullMeasurableSet_pairEv (j₁ j₂ : ℤ) : NullMeasurableSet (pairEv F μ ρ j₁ j₂) P :=
  (nullMeasurableSet_disj hreg _ _).inter ((nullMeasurableSet_stay hreg 0 _).inter
    (nullMeasurableSet_stay hreg 0 _))

theorem nullMeasurableSet_tripleEv (a b c : ℤ) : NullMeasurableSet (tripleEv F μ ρ a b c) P :=
  (nullMeasurableSet_disj hreg _ _).inter ((nullMeasurableSet_disj hreg _ _).inter
    ((nullMeasurableSet_disj hreg _ _).inter ((nullMeasurableSet_stay hreg 0 _).inter
      ((nullMeasurableSet_stay hreg 0 _).inter (nullMeasurableSet_stay hreg 0 _)))))

end Measurability

/-! ### Coalescence, meeting and disjointness -/

theorem Coalesce.symm' {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨b, a, fun n => (hab n).symm⟩

theorem Coalesce.trans' {g h k : ℕ → ℤ × ℤ} (h₁ : Coalesce g h) (h₂ : Coalesce h k) :
    Coalesce g k := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, b + d, fun n => ?_⟩
  -- `g (a + c + n) = h (b + c + n) = k (d + b + n)`
  have e1 := hab (c + n)
  have e2 := hcd (b + n)
  rw [show a + (c + n) = a + c + n by omega] at e1
  rw [e1, show b + (c + n) = c + (b + n) by omega, e2]
  congr 1; omega

theorem not_disj_of_coalesce {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : ¬ Disj g h := by
  obtain ⟨a, b, hab⟩ := hc
  exact fun hd => hd a b (by simpa using hab 0)

theorem disj_or_coalesce {B : Barriers μ ρ F} (hreg : Regular B ω) (x y : ℤ × ℤ) :
    Disj (upper F μ ρ ω x) (upper F μ ρ ω y) ∨
      Coalesce (upper F μ ρ ω x) (upper F μ ρ ω y) := by
  by_cases h : Disj (upper F μ ρ ω x) (upper F μ ρ ω y)
  · exact Or.inl h
  · simp only [Disj, not_forall, not_not] at h
    obtain ⟨i, j, hij⟩ := h
    exact Or.inr (coalesce_of_meet hreg hij)

/-! ### The pair event -/

/-- Covariance at base points: `G(τ_z ω, x) = G(ω, x + z) - z`. -/
theorem upper_envAct_apply {B : Barriers μ ρ F} (hreg : Regular B ω) (z x : ℤ × ℤ) (n : ℕ) :
    upper F μ ρ (envAct z ω) x n = upper F μ ρ ω (x + z) n - z :=
  congrFun (upper_envAct hreg z x) n

theorem disj_sub {g h : ℕ → ℤ × ℤ} (z : ℤ × ℤ) :
    Disj (fun n => g n - z) (fun n => h n - z) ↔ Disj g h := by
  simp only [Disj, ne_eq, sub_left_inj]

theorem stay_sub {g : ℕ → ℤ × ℤ} (N : ℤ) (z : ℤ × ℤ) :
    Stay F (N - (F.R z).1) (fun n => g n - z) ↔ Stay F N g := by
  simp only [Stay, map_sub, Prod.fst_sub]
  exact forall_congr' fun i => imp_congr_right fun _ => by omega

/-- Translates of the base-line events. -/
theorem upper_base_shift {B : Barriers μ ρ F} (hreg : Regular B ω) (s t k : ℤ) :
    upper F μ ρ (envAct (base F s k) ω) (base F 0 t) =
      fun n => upper F μ ρ ω (base F s (t + k)) n - base F s k := by
  funext n
  rw [upper_envAct_apply hreg, base_add, zero_add]

theorem mem_pairEv_shift {B : Barriers μ ρ F} (hreg : Regular B ω) (j₁ j₂ k : ℤ) :
    envAct (base F 0 k) ω ∈ pairEv F μ ρ j₁ j₂ ↔
      Disj (upper F μ ρ ω (base F 0 (j₁ + k))) (upper F μ ρ ω (base F 0 (j₂ + k))) ∧
        Stay F 0 (upper F μ ρ ω (base F 0 (j₁ + k))) ∧
        Stay F 0 (upper F μ ρ ω (base F 0 (j₂ + k))) := by
  simp only [pairEv, mem_ofPred_eq, upper_base_shift hreg, disj_sub]
  have h0 : (F.R (base F 0 k)).1 = 0 := by rw [R_base]
  have := @stay_sub F (upper F μ ρ ω (base F 0 (j₁ + k))) 0 (base F 0 k)
  have := @stay_sub F (upper F μ ρ ω (base F 0 (j₂ + k))) 0 (base F 0 k)
  simp_all

theorem disj_symm {g h : ℕ → ℤ × ℤ} (hd : Disj g h) : Disj h g :=
  fun i j e => hd j i e.symm

theorem pairEv_symm (j₁ j₂ : ℤ) : pairEv F μ ρ j₁ j₂ = pairEv F μ ρ j₂ j₁ := by
  ext ω
  simp only [pairEv, mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨disj_symm h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨disj_symm h1, h3, h2⟩⟩

/-- Some two selected rays are disjoint with positive probability. -/
theorem exists_disj [IsProbabilityMeasure P] {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω)
    (hnc : ¬ ∀ᵐ ω ∂P, ∀ x y, Coalesce (upper F μ ρ ω x) (upper F μ ρ ω y)) :
    ∃ x y, P {ω | Regular B ω ∧ Disj (upper F μ ρ ω x) (upper F μ ρ ω y)} ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  apply hnc
  rw [ae_iff]
  refine measure_mono_null (t := {ω | ¬ Regular B ω} ∪
    ⋃ x, ⋃ y, {ω | Regular B ω ∧ Disj (upper F μ ρ ω x) (upper F μ ρ ω y)}) ?_
    (measure_union_null (ae_iff.1 hreg) (measure_iUnion_null fun x => measure_iUnion_null
      fun y => hall x y))
  intro ω hω
  simp only [mem_ofPred_eq, not_forall] at hω
  by_cases hr : Regular B ω
  · obtain ⟨x, y, hxy⟩ := hω
    rcases disj_or_coalesce hr x y with h | h
    · exact Or.inr (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨y, hr, h⟩⟩)
    · exact absurd h hxy
  · exact Or.inl hr

/-- The suffix of a selected ray after its last visit to `{s = N}`. -/
theorem exists_lastVisit_upper {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) {N : ℤ}
    (hN : (F.R x).1 ≤ N) : ∃ lv t, upper F μ ρ ω x lv = base F N t ∧
      Stay F N (upper F μ ρ ω (base F N t)) ∧
      upper F μ ρ ω (base F N t) = fun n => upper F μ ρ ω x (lv + n) := by
  have hg := isTop_upper hreg x
  obtain ⟨lv, -, hlv1, hlv2⟩ := Planar.exists_lastVisit (f := fun n => F.R (upper F μ ρ ω x n))
    (fun n => F.adj_grid (hg.1.1.2.1 n)) (tendsto_fst_of_mem hreg hg.1) (i := 0)
    (show (F.R (upper F μ ρ ω x 0)).1 ≤ N by rw [hg.1.1.1]; exact hN)
  have hlv1' : (F.R (upper F μ ρ ω x lv)).1 = N := hlv1
  have e : base F N (F.R (upper F μ ρ ω x lv)).2 = upper F μ ρ ω x lv := by
    show F.R.symm (N, _) = _
    rw [AddEquiv.symm_apply_eq]
    exact Prod.ext hlv1'.symm rfl
  refine ⟨lv, (F.R (upper F μ ρ ω x lv)).2, e.symm, ?_, ?_⟩
  · rw [e, upper_suffix hreg]
    intro i hi
    exact hlv2 (lv + i) (by omega)
  · rw [e, upper_suffix hreg]

/-- **Two disjoint rays from the base line.** -/
theorem exists_pairEv [IsProbabilityMeasure P] (hP : AssumptionA1 P) {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω)
    (hnc : ¬ ∀ᵐ ω ∂P, ∀ x y, Coalesce (upper F μ ρ ω x) (upper F μ ρ ω y)) :
    ∃ j₁ j₂, j₁ < j₂ ∧ P (pairEv F μ ρ j₁ j₂) ≠ 0 := by
  obtain ⟨F₀, hF₀, hiid, -, -⟩ := hP
  have hE := isStationaryExtension_self hiid
  obtain ⟨x, y, hxy⟩ := exists_disj hreg hnc
  set N := max (F.R x).1 (F.R y).1
  -- last visits to `{s = N}`
  set E : ℤ × ℤ → Set Config := fun q => {ω | Regular B ω ∧
    Disj (upper F μ ρ ω (base F N q.1)) (upper F μ ρ ω (base F N q.2)) ∧
    Stay F N (upper F μ ρ ω (base F N q.1)) ∧ Stay F N (upper F μ ρ ω (base F N q.2))}
  obtain ⟨⟨t₁, t₂⟩, ht⟩ : ∃ q, P (E q) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hxy (measure_mono_null (fun ω ⟨hr, hd⟩ => ?_) (measure_iUnion_null hall))
    obtain ⟨lx, tx, hx1, hx2, hx3⟩ := exists_lastVisit_upper hr x (le_max_left _ _ : _ ≤ N)
    obtain ⟨ly, ty, hy1, hy2, hy3⟩ := exists_lastVisit_upper hr y (le_max_right _ _ : _ ≤ N)
    refine mem_iUnion.2 ⟨(tx, ty), hr, ?_, hx2, hy2⟩
    simp only
    rw [hx3, hy3]
    exact fun i j => hd (lx + i) (ly + j)
  -- translate to the base line `{s = 0}`
  have hsub : E (t₁, t₂) ⊆ envAct (base F N 0) ⁻¹' pairEv F μ ρ t₁ t₂ := by
    rintro ω ⟨hr, hd, hs1, hs2⟩
    simp only [mem_preimage, pairEv, mem_ofPred_eq, upper_base_shift hr, add_zero, disj_sub]
    have h0 : (F.R (base F N 0)).1 = N := by rw [R_base]
    refine ⟨hd, ?_, ?_⟩
    · have := (stay_sub (g := upper F μ ρ ω (base F N t₁)) N (base F N 0)).2 hs1
      rwa [h0, sub_self] at this
    · have := (stay_sub (g := upper F μ ρ ω (base F N t₂)) N (base F N 0)).2 hs2
      rwa [h0, sub_self] at this
  have hpos : P (pairEv F μ ρ t₁ t₂) ≠ 0 := by
    intro h0
    apply ht
    refine measure_mono_null hsub ?_
    rw [(hE.measurePreserving_act (base F N 0)).measure_preimage
      (nullMeasurableSet_pairEv hreg t₁ t₂)]
    exact h0
  -- the two base points differ
  have hne : t₁ ≠ t₂ := by
    rintro rfl
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero ht
    obtain ⟨hr, hd, -, -⟩ := hω
    exact hd 0 0 rfl
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨t₁, t₂, h, hpos⟩
  · exact ⟨t₂, t₁, h, by rwa [pairEv_symm]⟩

/-! ### The triple event -/

/-- Three of four rays from the base line are pairwise disjoint. -/
theorem tripleEv_of_pairs {B : Barriers μ ρ F} (hreg : Regular B ω) {j₁ j₂ j₃ j₄ : ℤ}
    (h12 : j₁ < j₂) (h23 : j₂ < j₃) (h34 : j₃ < j₄) (hp : ω ∈ pairEv F μ ρ j₁ j₂)
    (hq : ω ∈ pairEv F μ ρ j₃ j₄) : ω ∈ tripleEv F μ ρ j₁ j₂ j₄ := by
  obtain ⟨hd12, hs1, hs2⟩ := hp
  obtain ⟨hd34, hs3, hs4⟩ := hq
  set G : ℤ → ℕ → ℤ × ℤ := fun j => upper F μ ρ ω (base F 0 j)
  have hG : ∀ j, G j ∈ directedRays ω (contactArc μ ρ) (base F 0 j) := fun j =>
    (isTop_upper hreg (base F 0 j)).1
  have hadj : ∀ j n, Planar.squareLattice.Adj (F.R (G j n)) (F.R (G j (n + 1))) :=
    fun j n => F.adj_grid ((hG j).1.2.1 n)
  have h0 : ∀ j, F.R (G j 0) = (0, j) := fun j => by
    rw [(hG j).1.1, R_base]
  have hnn : ∀ j, Stay F 0 (G j) → ∀ n, 0 ≤ (F.R (G j n)).1 := by
    intro j hs n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h0]
    · exact (hs n hn).le
  have ht : ∀ j, Tendsto (fun n => (F.R (G j n)).1) atTop atTop := fun j =>
    tendsto_fst_of_mem hreg (hG j)
  -- a ray between two meeting rays meets one of them
  have hbetween : ∀ {a b c}, a < b → b < c → Stay F 0 (G a) → Stay F 0 (G b) →
      Stay F 0 (G c) → ¬ Disj (G a) (G c) → ¬ Disj (G b) (G a) ∨ ¬ Disj (G b) (G c) := by
    intro a b c hab hbc hsa hsb hsc hac
    simp only [Disj, not_forall, not_not] at hac
    obtain ⟨i, j, hij⟩ := hac
    obtain ⟨k, ⟨i', -, hk⟩ | ⟨j', -, hk⟩⟩ := exists_meet_of_between (hadj a) (hadj b) (hadj c)
      (h0 a) (h0 b) (h0 c) hab hbc (hnn a hsa) (hnn b hsb) (hnn c hsc) (ht b)
      (congrArg F.R hij)
    · exact Or.inl fun hd => hd k i' (F.injective hk)
    · exact Or.inr fun hd => hd k j' (F.injective hk)
  have hco : ∀ {a b}, ¬ Disj (G a) (G b) → Coalesce (G a) (G b) := by
    intro a b h
    simp only [Disj, not_forall, not_not] at h
    obtain ⟨i, j, hij⟩ := h
    exact coalesce_of_meet hreg hij
  -- `G j₂` and `G j₄` are disjoint
  have hd24 : Disj (G j₂) (G j₄) := by
    by_contra h24
    rcases hbetween h23 h34 hs2 hs3 hs4 h24 with h | h
    · exact not_disj_of_coalesce (Coalesce.trans' (hco h) (hco h24)) hd34
    · exact not_disj_of_coalesce (hco h) hd34
  have hd14 : Disj (G j₁) (G j₄) := by
    by_contra h14
    rcases hbetween h12 (h23.trans h34) hs1 hs2 hs4 h14 with h | h
    · exact h (disj_symm hd12)
    · exact h hd24
  exact ⟨hd12, hd14, hd24, hs1, hs2, hs4⟩

/-- **Three disjoint rays from the base line.** -/
theorem exists_tripleEv [IsProbabilityMeasure P] (hP : AssumptionA1 P) {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) {j₁ j₂ : ℤ} (h12 : j₁ < j₂)
    (hpos : P (pairEv F μ ρ j₁ j₂) ≠ 0) :
    ∃ c, j₂ < c ∧ P (tripleEv F μ ρ j₁ j₂ c) ≠ 0 := by
  obtain ⟨F₀, hF₀, hiid, -, -⟩ := hP
  have hE := isStationaryExtension_self hiid
  set e := base F 0 1
  have hrec := (MeasurePreserving.conservative (hE.measurePreserving_act e)).frequently_measure_inter_ne_zero
    (nullMeasurableSet_pairEv hreg j₁ j₂) hpos
  obtain ⟨m, hm0, hm⟩ := (hrec.and_eventually (eventually_gt_atTop (j₂ - j₁).toNat)).exists
  refine ⟨j₂ + m, by omega, fun h0 => hm0 (measure_mono_null ?_ (measure_union_null h0
    (ae_iff.1 hreg)))⟩
  rintro ω ⟨hp, hq⟩
  by_cases hr : Regular B ω
  · left
    have hq' : envAct ((m : ℤ) • e) ω ∈ pairEv F μ ρ j₁ j₂ := by
      rwa [mem_preimage, hE.iterate_act e m ω] at hq
    have hme : ((m : ℤ) • e) = base F 0 m := by
      simp only [e, base, ← map_zsmul, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    rw [hme, mem_pairEv_shift hr] at hq'
    exact tripleEv_of_pairs hr h12 (by omega) (by omega) hp hq'
  · exact Or.inr hr

end AhlbergHoffman.R418.Three
