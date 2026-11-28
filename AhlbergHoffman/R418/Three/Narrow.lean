/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Three.Main

/-!
# The `three` lemma: narrow crossings

`ae_narrow`: on the event that the selected rays from `(0, a)` and `(0, c)` are disjoint and stay in
`{s > 0}`, almost surely the gap between their first hits of `{s = N}` is `o(N)` along a
subsequence: `liminf_N gap_N / N = 0`.

Otherwise the gap is at least `εN` for all large `N` on an event of positive probability. By
Poincaré recurrence for the transverse translation, a typical configuration of this event sees
arbitrarily many disjoint translates of it on the base line. First hits are monotone in the
starting order (`Three.firstHit_snd_le`), so `K` translates give `K` disjoint intervals of length
`εN` on `{s = N}`, while all first hits stay in a cone `|t| ≤ CN` (`S_ρ` lies in a strict
half-plane). Taking `K > 2C/ε` is a contradiction.

`nullMeasurableSet_fh_pred`, `nullMeasurableSet_fh_rel`: events about first hits of selected rays
are measurable for the completed field.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Three

open Trap

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {P : Measure Config} {ω : Config}

/-- The transverse coordinate of the first hit of `{s = N}` by the frame image of `g`. -/
noncomputable def fhT (F : Frame) (g : ℕ → ℤ × ℤ) (N : ℤ) : ℤ := (Planar.firstHit (F.R ∘ g) N).2

theorem firstHit_eq_iff (f : ℕ → ℤ × ℤ) (N : ℤ) (v : ℤ × ℤ) :
    Planar.firstHit f N = v ↔
      (∃ n, (f n).1 = N ∧ (∀ m < n, (f m).1 ≠ N) ∧ f n = v) ∨ ((∀ m, (f m).1 ≠ N) ∧ f 0 = v) := by
  unfold Planar.firstHit
  by_cases hS : {n | (f n).1 = N}.Nonempty
  · have hmem := Nat.sInf_mem hS
    constructor
    · intro h
      exact Or.inl ⟨_, hmem, fun m hm => Nat.notMem_of_lt_sInf hm, h⟩
    · rintro (⟨n, hn, hlt, rfl⟩ | ⟨hno, -⟩)
      · congr 1
        refine le_antisymm (Nat.sInf_le hn) ?_
        by_contra hlt'
        exact hlt _ (not_le.1 hlt') hmem
      · exact absurd hmem (hno _)
  · have hemp : {n | (f n).1 = N} = ∅ := not_nonempty_iff_eq_empty.1 hS
    rw [hemp, Nat.sInf_empty]
    constructor
    · intro h
      exact Or.inr ⟨fun m hm => hS ⟨m, hm⟩, h⟩
    · rintro (⟨n, hn, -, -⟩ | ⟨-, h⟩)
      · exact absurd ⟨n, hn⟩ hS
      · exact h

section Measurability

variable [IsProbabilityMeasure P] {B : Barriers μ ρ F} (hreg : ∀ᵐ ω ∂P, Regular B ω)
include hreg

theorem nullMeasurableSet_firstHit_eq (x : ℤ × ℤ) (N : ℤ) (v : ℤ × ℤ) :
    NullMeasurableSet {ω | Planar.firstHit (F.R ∘ upper F μ ρ ω x) N = v} P := by
  have e : {ω | Planar.firstHit (F.R ∘ upper F μ ρ ω x) N = v} =
      (⋃ n, {ω | (F.R (upper F μ ρ ω x n)).1 = N} ∩
        (⋂ m : Fin n, {ω | (F.R (upper F μ ρ ω x m)).1 ≠ N}) ∩
          {ω | F.R (upper F μ ρ ω x n) = v}) ∪
      ((⋂ m, {ω | (F.R (upper F μ ρ ω x m)).1 ≠ N}) ∩ {ω | F.R (upper F μ ρ ω x 0) = v}) := by
    ext ω
    simp only [mem_ofPred_eq, firstHit_eq_iff, Function.comp, mem_union, mem_iUnion,
      mem_inter_iff, mem_iInter]
    constructor
    · rintro (⟨n, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨n, ⟨h1, fun m => h2 m m.2⟩, h3⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (⟨n, ⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨n, h1, fun m hm => h2 ⟨m, hm⟩, h3⟩
      · exact Or.inr ⟨h1, h2⟩
  rw [e]
  refine NullMeasurableSet.union (NullMeasurableSet.iUnion fun n => ?_) ?_
  · exact ((nullMeasurableSet_upper_pred hreg x n (fun w => (F.R w).1 = N)).inter
      (NullMeasurableSet.iInter fun m : Fin n =>
        nullMeasurableSet_upper_pred hreg x (m : ℕ) (fun w => (F.R w).1 ≠ N))).inter
      (nullMeasurableSet_upper_pred hreg x n (fun w => F.R w = v))
  · exact (NullMeasurableSet.iInter fun m =>
      nullMeasurableSet_upper_pred hreg x m (fun w => (F.R w).1 ≠ N)).inter
      (nullMeasurableSet_upper_pred hreg x 0 (fun w => F.R w = v))

theorem nullMeasurableSet_fh_pred (x : ℤ × ℤ) (N : ℤ) (p : ℤ × ℤ → Prop) :
    NullMeasurableSet {ω | p (Planar.firstHit (F.R ∘ upper F μ ρ ω x) N)} P := by
  have e : {ω | p (Planar.firstHit (F.R ∘ upper F μ ρ ω x) N)} =
      ⋃ v : {v : ℤ × ℤ // p v}, {ω | Planar.firstHit (F.R ∘ upper F μ ρ ω x) N = v} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩
  rw [e]
  exact NullMeasurableSet.iUnion fun v => nullMeasurableSet_firstHit_eq hreg x N v

theorem nullMeasurableSet_fh_rel (x y : ℤ × ℤ) (N M : ℤ) (r : ℤ × ℤ → ℤ × ℤ → Prop) :
    NullMeasurableSet {ω | r (Planar.firstHit (F.R ∘ upper F μ ρ ω x) N)
      (Planar.firstHit (F.R ∘ upper F μ ρ ω y) M)} P := by
  have e : {ω | r (Planar.firstHit (F.R ∘ upper F μ ρ ω x) N)
      (Planar.firstHit (F.R ∘ upper F μ ρ ω y) M)} =
      ⋃ v : ℤ × ℤ, {ω | Planar.firstHit (F.R ∘ upper F μ ρ ω x) N = v} ∩
        {ω | r v (Planar.firstHit (F.R ∘ upper F μ ρ ω y) M)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨v, hv, h⟩ => hv ▸ h⟩
  rw [e]
  exact NullMeasurableSet.iUnion fun v =>
    (nullMeasurableSet_firstHit_eq hreg x N v).inter (nullMeasurableSet_fh_pred hreg y M _)

end Measurability

/-! ### Translates and first hits -/

theorem fhT_sub (g : ℕ → ℤ × ℤ) (k N : ℤ) :
    fhT F (fun n => g n - base F 0 k) N = fhT F g N - k := by
  unfold fhT
  have e : (F.R ∘ fun n => g n - base F 0 k) = fun n => (F.R ∘ g) n + (0, -k) := by
    funext n
    simp only [Function.comp]
    rw [map_sub, R_base]
    ext <;> simp [sub_eq_add_neg]
  have := firstHit_add (F.R ∘ g) (0, -k) N
  simp only [add_zero] at this
  rw [e, this]
  simp [sub_eq_add_neg]

/-- Selected rays coalesce once they meet. -/
theorem upper_coal {B : Barriers μ ρ F} (hreg : Regular B ω) {x y : ℤ × ℤ} {i k : ℕ}
    (h : upper F μ ρ ω x i = upper F μ ρ ω y k) (n : ℕ) :
    upper F μ ρ ω x (i + n) = upper F μ ρ ω y (k + n) := by
  have e1 := congrFun (upper_suffix hreg x i) n
  have e2 := congrFun (upper_suffix hreg y k) n
  rw [← e1, ← e2, h]

/-- First hits of selected rays from the base line are monotone. -/
theorem fhT_le {B : Barriers μ ρ F} (hreg : Regular B ω) {p q : ℤ} (hpq : p < q)
    (hp : Stay F 0 (upper F μ ρ ω (base F 0 p))) (hq : Stay F 0 (upper F μ ρ ω (base F 0 q)))
    {N : ℤ} (hN : 0 ≤ N) :
    fhT F (upper F μ ρ ω (base F 0 p)) N ≤ fhT F (upper F μ ρ ω (base F 0 q)) N := by
  have hgp := isTop_upper hreg (base F 0 p)
  have hgq := isTop_upper hreg (base F 0 q)
  have hnn : ∀ t, Stay F 0 (upper F μ ρ ω (base F 0 t)) →
      ∀ n, 0 ≤ (F.R (upper F μ ρ ω (base F 0 t) n)).1 := by
    intro t hs n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(isTop_upper hreg (base F 0 t)).1.1.1, R_base]
    · exact (hs n hn).le
  exact firstHit_snd_le (P := F.R ∘ upper F μ ρ ω (base F 0 p))
    (Q := F.R ∘ upper F μ ρ ω (base F 0 q)) (fun n => F.adj_grid (hgp.1.1.2.1 n))
    (fun n => F.adj_grid (hgq.1.1.2.1 n)) (by simp [hgp.1.1.1, R_base])
    (by simp [hgq.1.1.1, R_base]) hpq (hnn p hp) (hnn q hq) (tendsto_fst_of_mem hreg hgp.1)
    (tendsto_fst_of_mem hreg hgq.1)
    (fun i k h n => by
      simp only [Function.comp] at h ⊢
      rw [upper_coal hreg (F.injective h)]) hN

/-- First hits of a selected ray lie in a cone. -/
theorem eventually_fhT_cone {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) :
    ∀ᶠ M : ℤ in atTop, (F.slope B.ulo - 1) * M ≤ (fhT F (upper F μ ρ ω x) M : ℝ) ∧
      (fhT F (upper F μ ρ ω x) M : ℝ) ≤ (F.slope B.uhi + 1) * M := by
  have hg := isTop_upper hreg x
  have hadj : ∀ n, Planar.squareLattice.Adj ((F.R ∘ upper F μ ρ ω x) n)
      ((F.R ∘ upper F μ ρ ω x) (n + 1)) := fun n => F.adj_grid (hg.1.1.2.1 n)
  have hs := tendsto_fst_of_mem hreg hg.1
  filter_upwards [eventually_firstHit hadj hs (eventually_cone_of_isDirectedIn B hg.1.2 one_pos),
    eventually_ge_atTop ((F.R ∘ upper F μ ρ ω x) 0).1] with M hM hM0
  obtain ⟨m, hm, hm1, -⟩ := Planar.firstHit_spec hadj hs hM0
  obtain ⟨-, h1, h2⟩ := hM
  rw [hm] at h1 h2
  simp only [fhT, hm]
  rw [hm1] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Narrow crossings -/

/-- The gap between the first hits of `{s = N}` by the rays from `(0, a)` and `(0, c)`. -/
noncomputable def gap (F : Frame) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (ω : Config) (a c : ℤ)
    (N : ℤ) : ℤ :=
  fhT F (upper F μ ρ ω (base F 0 c)) N - fhT F (upper F μ ρ ω (base F 0 a)) N

theorem gap_shift {B : Barriers μ ρ F} (hreg : Regular B ω) (a c k N : ℤ) :
    gap F μ ρ (envAct (base F 0 k) ω) a c N = gap F μ ρ ω (a + k) (c + k) N := by
  simp only [gap, upper_base_shift hreg, fhT_sub]
  ring

/-- **Narrow crossings** (display `narrow`). -/
theorem ae_narrow [IsProbabilityMeasure P] (hP : AssumptionA1 P) {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) {a c : ℤ} (hac : a < c) :
    ∀ᵐ ω ∂P, ω ∈ pairEv F μ ρ a c → ∀ ε > 0, ∃ᶠ N : ℕ in atTop,
      (gap F μ ρ ω a c N : ℝ) ≤ ε * N := by
  obtain ⟨F₀, hF₀, hiid, -, -⟩ := hP
  have hE := isStationaryExtension_self hiid
  set e := base F 0 1
  set lo := F.slope B.ulo
  set hi := F.slope B.uhi
  -- it suffices to treat `ε = 1/(q+1)`
  suffices h : ∀ q : ℕ, ∀ᵐ ω ∂P, ω ∈ pairEv F μ ρ a c → ∃ᶠ N : ℕ in atTop,
      (gap F μ ρ ω a c N : ℝ) ≤ 1 / ((q : ℝ) + 1) * N by
    filter_upwards [ae_all_iff.2 h] with ω hω hp ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    exact (hω q hp).mono fun N hN => hN.trans (by
      have : (0 : ℝ) ≤ N := N.cast_nonneg
      nlinarith)
  intro q
  set ε : ℝ := 1 / ((q : ℝ) + 1) with hεdef
  have hε : 0 < ε := by positivity
  by_contra hbad
  rw [ae_iff] at hbad
  -- the bad event at a deterministic threshold
  set Bad : ℕ → Set Config := fun N₀ => pairEv F μ ρ a c ∩
    ⋂ N : ℕ, {ω | N₀ ≤ N → ε * N < (gap F μ ρ ω a c N : ℝ)}
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, P (Bad N₀) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hbad (measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hall))
    simp only [mem_ofPred_eq, not_imp, Filter.not_frequently, not_le] at hω
    obtain ⟨hp, hev⟩ := hω
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    exact mem_iUnion.2 ⟨N₀, hp, mem_iInter.2 fun N hN => hN₀ N hN⟩
  have hBadm : NullMeasurableSet (Bad N₀) P := by
    refine (nullMeasurableSet_pairEv hreg a c).inter (NullMeasurableSet.iInter fun N => ?_)
    by_cases hN : N₀ ≤ N
    · have : {ω | N₀ ≤ N → ε * N < (gap F μ ρ ω a c N : ℝ)} =
          {ω | (fun v w : ℤ × ℤ => ε * N < ((v.2 - w.2 : ℤ) : ℝ))
            (Planar.firstHit (F.R ∘ upper F μ ρ ω (base F 0 c)) N)
            (Planar.firstHit (F.R ∘ upper F μ ρ ω (base F 0 a)) N)} := by
        ext ω; simp [hN, gap, fhT]
      rw [this]
      exact nullMeasurableSet_fh_rel hreg (base F 0 c) (base F 0 a) N N
        (fun v w => ε * N < ((v.2 - w.2 : ℤ) : ℝ))
    · have : {ω | N₀ ≤ N → ε * N < (gap F μ ρ ω a c N : ℝ)} = univ := by
        ext ω; simp [hN]
      rw [this]; exact MeasurableSet.univ.nullMeasurableSet
  -- a configuration returning infinitely often to the bad event
  have hrec := (MeasurePreserving.conservative (hE.measurePreserving_act e)).ae_mem_imp_frequently_image_mem
    hBadm
  obtain ⟨ω, hω, hregω, hret⟩ : ∃ ω, ω ∈ Bad N₀ ∧ Regular B ω ∧
      ∃ᶠ k in atTop, (envAct e)^[k] ω ∈ Bad N₀ := by
    have := (frequently_ae_mem_iff.2 hN₀).and_eventually (hrec.and hreg)
    obtain ⟨ω, h1, h2, h3⟩ := this.exists
    exact ⟨ω, h1, h3, h2 h1⟩
  -- the translates
  have hk : ∀ k : ℕ, (envAct e)^[k] ω ∈ Bad N₀ →
      Disj (upper F μ ρ ω (base F 0 (a + k))) (upper F μ ρ ω (base F 0 (c + k))) ∧
      Stay F 0 (upper F μ ρ ω (base F 0 (a + k))) ∧
      Stay F 0 (upper F μ ρ ω (base F 0 (c + k))) ∧
      ∀ N : ℕ, N₀ ≤ N → ε * N < (gap F μ ρ ω (a + k) (c + k) N : ℝ) := by
    intro k hkB
    rw [hE.iterate_act e k ω] at hkB
    have hme : ((k : ℤ) • e) = base F 0 k := by
      simp only [e, base, ← map_zsmul, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    rw [show (k • e : ℤ × ℤ) = ((k : ℤ) • e) by simp, hme] at hkB
    obtain ⟨hp, hg⟩ := hkB
    rw [mem_pairEv_shift hregω] at hp
    refine ⟨hp.1, hp.2.1, hp.2.2, fun N hN => ?_⟩
    have := mem_iInter.1 hg N hN
    rwa [gap_shift hregω] at this
  -- the cone bound
  set D := (c - a).toNat + 1
  have hnext : ∀ m, ∃ k, m ≤ k ∧ (envAct e)^[k] ω ∈ Bad N₀ := fun m =>
    (frequently_atTop.1 hret) m
  choose next hnext1 hnext2 using hnext
  set K : ℕ := ⌈(hi - lo + 2) / ε⌉₊ + 1
  obtain ⟨ks, hks0, hks⟩ : ∃ ks : ℕ → ℕ, ks 0 = next 0 ∧ ∀ i, ks (i + 1) = next (ks i + D) :=
    ⟨fun i => Nat.rec (next 0) (fun _ k => next (k + D)) i, rfl, fun i => rfl⟩
  have hksB : ∀ i, (envAct e)^[ks i] ω ∈ Bad N₀ := by
    intro i; cases i with
    | zero => rw [hks0]; exact hnext2 0
    | succ i => rw [hks]; exact hnext2 _
  have hksD : ∀ i, ks i + D ≤ ks (i + 1) := fun i => by rw [hks]; exact hnext1 _
  -- first hits of the outer rays of the extreme translates are in the cone
  have hdata := fun i => hk (ks i) (hksB i)
  set fA : ℕ → ℕ → ℝ := fun i N => (fhT F (upper F μ ρ ω (base F 0 (a + ((ks i : ℕ) : ℤ)))) N : ℝ)
  set fC : ℕ → ℕ → ℝ := fun i N => (fhT F (upper F μ ρ ω (base F 0 (c + ((ks i : ℕ) : ℤ)))) N : ℝ)
  have hgapi : ∀ i (N : ℕ), N₀ ≤ N → ε * N < fC i N - fA i N := by
    intro i N hN
    have := (hdata i).2.2.2 N hN
    simpa [gap, fA, fC] using this
  have hmono : ∀ i (N : ℕ), fC i N ≤ fA (i + 1) N := by
    intro i N
    have h := fhT_le hregω (p := c + ((ks i : ℕ) : ℤ)) (q := a + ((ks (i + 1) : ℕ) : ℤ))
      (by have := hksD i; omega) (hdata i).2.2.1 (hdata (i + 1)).2.1 (N := N) (by positivity)
    simp only [fA, fC]
    exact_mod_cast h
  have hchain : ∀ (n N : ℕ), N₀ ≤ N → ((n : ℝ) + 1) * (ε * N) < fC n N - fA 0 N := by
    intro n N hN
    induction n with
    | zero => simpa using hgapi 0 N hN
    | succ n ih =>
      have h1 := hgapi (n + 1) N hN
      have h2 := hmono n N
      push_cast
      linarith
  -- the cone bound for the two extreme rays
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (eventually_fhT_cone (B := B) hregω
    (base F 0 (a + ((ks 0 : ℕ) : ℤ))))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (eventually_fhT_cone (B := B) hregω
    (base F 0 (c + ((ks K : ℕ) : ℤ))))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ M₁ ≤ N ∧ M₂ ≤ N := by
    refine ⟨N₀ + 1 + M₁.toNat + M₂.toNat, by omega, by omega, by omega, by omega⟩
  obtain ⟨hN0, hN1, hNM1, hNM2⟩ := hN
  have hlow := (hM₁ N hNM1).1
  have hup := (hM₂ N hNM2).2
  have hc := hchain K N hN0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hK : (hi - lo + 2) / ε < K := by
    have := Nat.le_ceil ((hi - lo + 2) / ε)
    have : ((⌈(hi - lo + 2) / ε⌉₊ + 1 : ℕ) : ℝ) = (⌈(hi - lo + 2) / ε⌉₊ : ℝ) + 1 := by push_cast; ring
    simp only [K]
    linarith
  have hK' : hi - lo + 2 < K * ε := by
    rwa [div_lt_iff₀ hε] at hK
  have : ((K : ℝ) + 1) * (ε * N) ≤ (hi - lo + 2) * N := by
    have e1 : fA 0 N = (fhT F (upper F μ ρ ω (base F 0 (a + ((ks 0 : ℕ) : ℤ)))) N : ℝ) := rfl
    have e2 : fC K N = (fhT F (upper F μ ρ ω (base F 0 (c + ((ks K : ℕ) : ℤ)))) N : ℝ) := rfl
    push_cast at hlow hup
    linarith
  nlinarith

end AhlbergHoffman.R418.Three
