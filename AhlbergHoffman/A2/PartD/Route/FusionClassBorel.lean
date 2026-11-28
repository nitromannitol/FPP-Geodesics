/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionClass

/-!
# Borel measurability of the nonemptiness test of the fusion classes

By compactness the class is nonempty iff for each depth `m` some path satisfies the conditions
approximately to depth `m` (existence of geodesic walks agreeing with the path up to `m`); the
approximate conditions read finitely many coordinates, so they form a countable union of measurable
events.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AhlbergHoffman.A2.PartD

/-- Approximate rayhood to depth `m`: a geodesic walk from `x` of length `≥ m` agreeing with `g` to `m`. -/
def fcAp (ω : Config) (x : ℤ × ℤ) (m : ℕ) (g : ℕ → ℤ × ℤ) : Prop :=
  ∃ z, ∃ p : grid.Walk x z, IsGeodesic ω p ∧ m ≤ p.length ∧ ∀ i ≤ m, p.getVert i = g i

theorem fcAp_mem_rays_iff (ω : Config) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    g ∈ rays ω x ↔ ∀ m, fcAp ω x m g := by
  constructor
  · intro hg k
    obtain ⟨p, hp, hlen, hpg⟩ := R418.Trap.exists_walk_of_ray hg k
    exact ⟨g k, p, hp, hlen.symm.le, hpg⟩
  · exact R418.Trap.mem_rays_of_approx

theorem fcAp_mono {ω : Config} {x : ℤ × ℤ} {m : ℕ} {g : ℕ → ℤ × ℤ}
    (h : fcAp ω x (m + 1) g) : fcAp ω x m g := by
  obtain ⟨z, p, hp, hl, hg⟩ := h
  exact ⟨z, p, hp, by omega, fun i hi => hg i (by omega)⟩

theorem fcAp_congr {ω : Config} {x : ℤ × ℤ} {m : ℕ} {g g' : ℕ → ℤ × ℤ}
    (h : ∀ i ≤ m, g i = g' i) : fcAp ω x m g ↔ fcAp ω x m g' := by
  constructor
  · rintro ⟨z, p, hp, hl, hg⟩
    exact ⟨z, p, hp, hl, fun i hi => (hg i hi).trans (h i hi)⟩
  · rintro ⟨z, p, hp, hl, hg⟩
    exact ⟨z, p, hp, hl, fun i hi => (hg i hi).trans (h i hi).symm⟩

theorem measurableSet_fcAp (x : ℤ × ℤ) (m : ℕ) (g : ℕ → ℤ × ℤ) :
    MeasurableSet {ω : Config | fcAp ω x m g} := by
  classical
  have hwalk (z : ℤ × ℤ) (p : grid.Walk x z) :
      MeasurableSet {ω : Config | IsGeodesic ω p ∧ m ≤ p.length ∧ ∀ i ≤ m, p.getVert i = g i} := by
    have hgeo : MeasurableSet {ω : Config | IsGeodesic ω p} := by
      change MeasurableSet {ω : Config | walkCost ω p = passageTime ω x z}
      exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime x z)
    exact hgeo.inter (MeasurableSet.const _)
  have : {ω : Config | fcAp ω x m g} = ⋃ z, ⋃ p : grid.Walk x z,
      {ω : Config | IsGeodesic ω p ∧ m ≤ p.length ∧ ∀ i ≤ m, p.getVert i = g i} := by
    ext ω; simp [fcAp]
  rw [this]
  exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion (hwalk z)

/-- The approximate fusion conditions of depth `m`. -/
def fcCond (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (m : ℕ)
    (h : ℕ → ℤ × ℤ) : Prop :=
  fcAp ω v m h ∧ (∀ i (hi : i < Q.length), h (i + 1) = Q[i]) ∧
    ∀ c ∈ C, (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2 ∧
      fcAp ω c.1 m (connectorRay c.1 c.2.1 h c.2.2)

/-- The number of coordinates of `h` read by `fcCond`. -/
def fcN (Q : List (ℤ × ℤ)) (C : List Connector) (m : ℕ) : ℕ :=
  m + Q.length + (C.map fun c => c.2.2).sum

theorem fc_le_sum {C : List Connector} {c : Connector} (hc : c ∈ C) :
    c.2.2 ≤ (C.map fun c => c.2.2).sum := by
  induction C with
  | nil => simp at hc
  | cons a C ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · simp
    · simp only [List.map_cons, List.sum_cons]; have := ih hc; omega

theorem fc_connectorRay_congr (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (q m : ℕ) {h h' : ℕ → ℤ × ℤ}
    (hh : ∀ i ≤ q + m, h i = h' i) :
    ∀ k ≤ m, connectorRay x π h q k = connectorRay x π h' q k := by
  intro k hk
  unfold connectorRay
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases hk' : k ≤ π.length
    · simp [h0, hk']
    · simp only [h0, hk', dite_false]
      exact hh _ (by omega)

theorem fcCond_congr {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {C : List Connector} {m : ℕ}
    {h h' : ℕ → ℤ × ℤ} (hh : ∀ i ≤ fcN Q C m, h i = h' i) :
    fcCond ω v Q C m h ↔ fcCond ω v Q C m h' := by
  unfold fcCond
  have hN : ∀ i, i ≤ m + Q.length → h i = h' i := fun i hi => hh i (by unfold fcN; omega)
  refine and_congr (fcAp_congr fun i hi => hN i (by omega)) (and_congr ?_ ?_)
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [hN (i + 1) (by omega)]
  · refine forall_congr' fun c => forall_congr' fun hc => ?_
    have hq := fc_le_sum hc
    have hq' : c.2.2 ≤ fcN Q C m := by unfold fcN; omega
    have hr : ∀ i ≤ c.2.2 + m, h i = h' i := fun i hi => hh i (by unfold fcN; omega)
    rw [hh _ hq']
    exact and_congr Iff.rfl (fcAp_congr (fc_connectorRay_congr _ _ _ _ hr))

theorem mem_fusionClass_iff (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector)
    (h : ℕ → ℤ × ℤ) : h ∈ fusionClass ω v Q C ↔ ∀ m, fcCond ω v Q C m h := by
  constructor
  · rintro ⟨⟨hr, hq⟩, hc⟩ m
    exact ⟨(fcAp_mem_rays_iff ω v h).1 hr m, hq, fun c hcC =>
      ⟨(hc c hcC).1, (fcAp_mem_rays_iff ω c.1 _).1 (hc c hcC).2 m⟩⟩
  · intro H
    refine ⟨⟨(fcAp_mem_rays_iff ω v h).2 fun m => (H m).1, (H 0).2.1⟩, fun c hc => ⟨(H 0).2.2 c hc |>.1,
      (fcAp_mem_rays_iff ω c.1 _).2 fun m => (H m).2.2 c hc |>.2⟩⟩

/-- The approximation sets. -/
def fcSet (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (m : ℕ) :
    Set (ℕ → ℤ × ℤ) :=
  {h | h ∈ R418.Trap.pathBox v ∧ fcCond ω v Q C m h}

/-- Extension of a finite prefix by its last value. -/
def fcExt (N : ℕ) (t : Fin (N + 1) → ℤ × ℤ) : ℕ → ℤ × ℤ := PartB.Transfer.finitePrefixSequence N t

theorem fcExt_restrict (N : ℕ) (h : ℕ → ℤ × ℤ) :
    ∀ i ≤ N, fcExt N (fun j : Fin (N + 1) => h j) i = h i := by
  intro i hi
  simp [fcExt, PartB.Transfer.finitePrefixSequence, min_eq_left hi]

theorem fcExt_mem_pathBox {v : ℤ × ℤ} {N : ℕ} {h : ℕ → ℤ × ℤ} (hh : h ∈ R418.Trap.pathBox v) :
    fcExt N (fun j : Fin (N + 1) => h j) ∈ R418.Trap.pathBox v := by
  intro i _
  by_cases hi : i ≤ N
  · rw [fcExt_restrict N h i hi]; exact hh i (mem_univ _)
  · have hN : fcExt N (fun j : Fin (N + 1) => h j) i = h N := by
      simp [fcExt, PartB.Transfer.finitePrefixSequence, min_eq_right (by omega : N ≤ i)]
    rw [hN]
    obtain ⟨a, b⟩ := hh N (mem_univ _)
    exact ⟨a.trans (by exact_mod_cast (by omega : N ≤ i)), b.trans (by exact_mod_cast (by omega : N ≤ i))⟩

theorem isClosed_fcSet (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (m : ℕ) :
    IsClosed (fcSet ω v Q C m) := by
  have hbox : IsClosed (R418.Trap.pathBox v) := (R418.Trap.isCompact_pathBox v).isClosed
  have hc : IsClosed {h : ℕ → ℤ × ℤ | fcCond ω v Q C m h} := by
    set N := fcN Q C m
    have : {h : ℕ → ℤ × ℤ | fcCond ω v Q C m h} =
        (fun h : ℕ → ℤ × ℤ => fun j : Fin (N + 1) => h j) ⁻¹'
          {t | fcCond ω v Q C m (fcExt N t)} := by
      ext h
      simp only [mem_ofPred_eq, mem_preimage]
      exact fcCond_congr fun i hi => (fcExt_restrict N h i hi).symm
    rw [this]
    exact (isClosed_discrete _).preimage (continuous_pi fun j => continuous_apply _)
  exact hbox.inter hc

theorem fcSet_antitone (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (m : ℕ) :
    fcSet ω v Q C (m + 1) ⊆ fcSet ω v Q C m := by
  rintro h ⟨hb, h1, h2, h3⟩
  exact ⟨hb, fcAp_mono h1, h2, fun c hc => ⟨(h3 c hc).1, fcAp_mono (h3 c hc).2⟩⟩

theorem fusionClass_nonempty_iff (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    (fusionClass ω v Q C).Nonempty ↔ ∀ m, (fcSet ω v Q C m).Nonempty := by
  constructor
  · rintro ⟨h, hh⟩ m
    exact ⟨h, R418.Trap.mem_pathBox_of_mem_rays hh.1.1, (mem_fusionClass_iff ω v Q C h).1 hh m⟩
  · intro H
    have hcomp : IsCompact (fcSet ω v Q C 0) :=
      (R418.Trap.isCompact_pathBox v).of_isClosed_subset (isClosed_fcSet ω v Q C 0)
        fun _ hh => hh.1
    obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m => fcSet ω v Q C m) (fcSet_antitone ω v Q C) H hcomp (isClosed_fcSet ω v Q C)
    exact ⟨h, (mem_fusionClass_iff ω v Q C h).2 fun m => (mem_iInter.1 hh m).2⟩

theorem measurableSet_fcCond (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (m : ℕ)
    (h : ℕ → ℤ × ℤ) : MeasurableSet {ω : Config | fcCond ω v Q C m h} := by
  have h3 : MeasurableSet {ω : Config | ∀ c ∈ C, (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2 ∧
      fcAp ω c.1 m (connectorRay c.1 c.2.1 h c.2.2)} := by
    have : {ω : Config | ∀ c ∈ C, (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2 ∧
        fcAp ω c.1 m (connectorRay c.1 c.2.1 h c.2.2)} =
        ⋂ c ∈ {c : Connector | c ∈ C}, ({ω : Config | (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) =
          h c.2.2} ∩ {ω | fcAp ω c.1 m (connectorRay c.1 c.2.1 h c.2.2)}) := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.biInter C.finite_toSet.countable fun c _ =>
      (MeasurableSet.const _).inter (measurableSet_fcAp _ _ _)
  have : {ω : Config | fcCond ω v Q C m h} = {ω | fcAp ω v m h} ∩
      ({ω | ∀ i (hi : i < Q.length), h (i + 1) = Q[i]} ∩ {ω | ∀ c ∈ C,
        (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2 ∧
          fcAp ω c.1 m (connectorRay c.1 c.2.1 h c.2.2)}) := by
    ext ω; simp [fcCond]
  rw [this]
  exact (measurableSet_fcAp _ _ _).inter ((MeasurableSet.const _).inter h3)

theorem measurableSet_fcSet_nonempty (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (m : ℕ) :
    MeasurableSet {ω : Config | (fcSet ω v Q C m).Nonempty} := by
  set N := fcN Q C m
  have : {ω : Config | (fcSet ω v Q C m).Nonempty} =
      ⋃ t : Fin (N + 1) → ℤ × ℤ, {ω : Config | fcExt N t ∈ R418.Trap.pathBox v} ∩
        {ω : Config | fcCond ω v Q C m (fcExt N t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨h, hb, hc⟩
      exact ⟨fun j => h j, fcExt_mem_pathBox hb,
        (fcCond_congr fun i hi => (fcExt_restrict N h i hi).symm).1 hc⟩
    · rintro ⟨t, hb, hc⟩
      exact ⟨fcExt N t, hb, hc⟩
  rw [this]
  exact MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter (measurableSet_fcCond v Q C m _)

/-- **Borel nonemptiness test**: the nonemptiness test of the class is Borel in `ω`.
Proof: by compactness (König) the class is nonempty iff for every depth `m` some finite prefix satisfies all
conditions up to depth `m`; each such condition is measurable in `ω` (measurable passage times), a countable
intersection of finite unions. -/
theorem measurableSet_fusionClass_nonempty_proof (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty} := by
  have : {ω : Config | (fusionClass ω v Q C).Nonempty} =
      ⋂ m : ℕ, {ω : Config | (fcSet ω v Q C m).Nonempty} := by
    ext ω; simp [fusionClass_nonempty_iff]
  rw [this]
  exact MeasurableSet.iInter fun m => measurableSet_fcSet_nonempty v Q C m

end AhlbergHoffman.A2.PartD
