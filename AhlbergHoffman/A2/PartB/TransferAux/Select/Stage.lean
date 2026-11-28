/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Select.Choice
public import AhlbergHoffman.A2.Core.Wedge

/-! # Measurable greedy construction of a ray prefix -/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Transfer

/-- A sequence which agrees with `p` through `m` and is constant afterwards. -/
def cylinderBase (p : ℕ → ℤ × ℤ) (m : ℕ) : ℕ → ℤ × ℤ :=
  fun i => if i ≤ m then p i else p m

/-- Extend a finite prefix by the least or greatest admissible next code digit. -/
noncomputable def stageNext (reverse : Bool) (v : ℤ × ℤ) (n : ℕ)
    (s : ℕ → ℤ × ℤ) (ω : Config) : ℕ → ℤ × ℤ :=
  codeChild s n (chooseCode reverse fun d =>
    HasRayPrefix v (n + 1) (codeChild s n d) ω)

/-- The prefix after choosing `r` additional vertices beyond index `m`. -/
noncomputable def prefixStage (reverse : Bool) (v : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) :
    ℕ → Config → ℕ → ℤ × ℤ
  | 0, _ => cylinderBase p m
  | r + 1, ω => stageNext reverse v (m + r) (prefixStage reverse v p m r ω) ω

/-- The selected infinite sequence, using `p` before the cylinder endpoint. -/
noncomputable def cylinderSelection (reverse : Bool) (v : ℤ × ℤ)
    (p : ℕ → ℤ × ℤ) (m : ℕ) (ω : Config) : ℕ → ℤ × ℤ :=
  fun i => if i ≤ m then p i else prefixStage reverse v p m (i - m) ω i

theorem measurable_stageNext (reverse : Bool) (v : ℤ × ℤ) (n : ℕ)
    {s : Config → ℕ → ℤ × ℤ} (hs : Measurable s) :
    Measurable (fun ω => stageNext reverse v n (s ω) ω) := by
  classical
  let P : Fin 4 → Config → Prop := fun d ω =>
    HasRayPrefix v (n + 1) (codeChild (s ω) n d) ω
  have hP (d : Fin 4) : MeasurableSet {ω | P d ω} := by
    change MeasurableSet {ω | HasRayPrefix v (n + 1) (codeChild (s ω) n d) ω}
    apply measurableSet_hasRayPrefix_comp
    exact measurable_codeChild hs measurable_const n
  have hd : Measurable (fun ω => chooseCode reverse (fun d => P d ω)) :=
    measurable_chooseCode reverse P hP
  change Measurable (fun ω => codeChild (s ω) n
    (chooseCode reverse (fun d => HasRayPrefix v (n + 1) (codeChild (s ω) n d) ω)))
  exact measurable_codeChild hs hd n

theorem measurable_prefixStage (reverse : Bool) (v : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) :
    ∀ r, Measurable (prefixStage reverse v p m r) := by
  intro r
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    change Measurable (fun ω => stageNext reverse v (m + r)
      (prefixStage reverse v p m r ω) ω)
    exact measurable_stageNext reverse v (m + r) ih

theorem prefixStage_succ_eq (reverse : Bool) (v : ℤ × ℤ) (p : ℕ → ℤ × ℤ)
    (m r : ℕ) (ω : Config) {i : ℕ} (hi : i ≤ m + r) :
    prefixStage reverse v p m (r + 1) ω i = prefixStage reverse v p m r ω i := by
  exact codeChild_eq_of_le hi

theorem prefixStage_stable (reverse : Bool) (v : ℤ × ℤ) (p : ℕ → ℤ × ℤ)
    (m r q : ℕ) (ω : Config) {i : ℕ} (hi : i ≤ m + r) :
    prefixStage reverse v p m (r + q) ω i = prefixStage reverse v p m r ω i := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show r + (q + 1) = (r + q) + 1 by omega]
    rw [prefixStage_succ_eq reverse v p m (r + q) ω (by omega)]
    exact ih

theorem cylinderSelection_eq_stage_prefix (reverse : Bool) (v : ℤ × ℤ)
    (p : ℕ → ℤ × ℤ) (m r : ℕ) (ω : Config) {i : ℕ} (hi : i ≤ m + r) :
    cylinderSelection reverse v p m ω i = prefixStage reverse v p m r ω i := by
  by_cases him : i ≤ m
  · simp only [cylinderSelection, ite_eq_left him]
    have hstable : prefixStage reverse v p m r ω i =
        prefixStage reverse v p m 0 ω i := by
      simpa using prefixStage_stable reverse v p m 0 r ω (by omega)
    rw [hstable]
    simp [prefixStage, cylinderBase, him]
  · have hir : i - m ≤ r := by omega
    simp only [cylinderSelection, ite_eq_right him]
    have himle : m ≤ i := by omega
    have hmi : m + (i - m) = i := Nat.add_sub_of_le himle
    have hstable := prefixStage_stable reverse v p m (i - m) (r - (i - m)) ω
      (hmi.symm.le)
    rw [Nat.add_sub_of_le hir] at hstable
    exact hstable.symm

theorem prefixStage_good (reverse : Bool) {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {m : ℕ}
    {ω : Config} (hω : IsMetricConfig ω)
    (hseed : ∃ g ∈ rays ω v, AgreeUpTo g p m) :
    ∀ r, HasRayPrefix v (m + r) (prefixStage reverse v p m r ω) ω := by
  classical
  intro r
  induction r with
  | zero =>
    obtain ⟨g, hg, hgp⟩ := hseed
    refine ⟨g, hg, ?_⟩
    intro i hi
    have him : i ≤ m := by omega
    change g i = cylinderBase p m i
    simp [cylinderBase, him]
    exact hgp i him
  | succ r ihr =>
    obtain ⟨g, hg, hgs⟩ := ihr
    let n := m + r
    have hgp : ∀ i ≤ n, prefixStage reverse v p m r ω i = g i := fun i hi => (hgs i hi).symm
    have hgp' : ∀ i ≤ n, prefixStage reverse v p m r ω i = g i := hgp
    have hplanar := Glue.isRay_planar hω.1 hg.2
    let d := turnDigit g n
    have hchild : HasRayPrefix v (n + 1)
        (codeChild (prefixStage reverse v p m r ω) n d) ω := by
      refine ⟨g, hg, ?_⟩
      intro i hi
      symm
      exact codeChild_eq_of_turnDigit hgp' rfl hplanar.adj i hi
    have hchosen := chooseCode_mem reverse
      (P := fun e => HasRayPrefix v (n + 1)
        (codeChild (prefixStage reverse v p m r ω) n e) ω)
      ⟨d, hchild⟩
    change HasRayPrefix v (n + 1)
      (codeChild (prefixStage reverse v p m r ω) n
        (chooseCode reverse fun e => HasRayPrefix v (n + 1)
          (codeChild (prefixStage reverse v p m r ω) n e) ω)) ω
    simpa [n, stageNext, Nat.add_assoc] using hchosen

theorem cylinderSelection_prefix (reverse : Bool) {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ}
    {m : ℕ} {ω : Config} (hω : IsMetricConfig ω)
    (hseed : ∃ g ∈ rays ω v, AgreeUpTo g p m) (n : ℕ) :
    HasRayPrefix v n (cylinderSelection reverse v p m ω) ω := by
  obtain ⟨g, hg, hgs⟩ := prefixStage_good reverse hω hseed (n - m)
  refine ⟨g, hg, ?_⟩
  intro i hi
  rw [cylinderSelection_eq_stage_prefix reverse v p m (n - m) ω (by omega)]
  exact hgs i (by omega)

theorem cylinderSelection_mem_rays (reverse : Bool) {v : ℤ × ℤ}
    {p : ℕ → ℤ × ℤ} {m : ℕ} {ω : Config} (hω : IsMetricConfig ω)
    (hseed : ∃ g ∈ rays ω v, AgreeUpTo g p m) :
    cylinderSelection reverse v p m ω ∈ rays ω v := by
  apply R418.Trap.mem_rays_of_approx
  intro n
  have hprefix := cylinderSelection_prefix reverse hω hseed n
  obtain ⟨z, q, hgeo, hlen, hq⟩ :=
    (hasRayPrefix_iff_longGeodesicExtension v n _ ω).mp hprefix n le_rfl
  exact ⟨z, q, hgeo, hlen, hq⟩

end AhlbergHoffman.A2.PartB.Transfer
