/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Exit marks, occurrence cuts and fine partitions of a continuous path

This file builds the fine exit partition, the preliminary `K`-exit marks and the
selected cuts.

Everything is stated for a curve `γ : ℝ → X` in a pseudometric space, parametrized by
occurrence time; compactness is used on time intervals only, with no simplicity
assumption on the path. No measure appears.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Geometry

theorem exists_first_exit {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    (hγ : Continuous γ) {a b K : ℝ} (hK : 0 < K)
    (hex : ∃ t ∈ Icc a b, K ≤ dist (γ t) (γ a)) :
    ∃ t, a < t ∧ t ≤ b ∧ dist (γ t) (γ a) = K ∧
      ∀ s ∈ Ico a t, dist (γ s) (γ a) < K := by
  let f := fun t => dist (γ t) (γ a)
  have hf : Continuous f := hγ.dist continuous_const
  have hlevel : (Icc a b ∩ {t | f t = K}).Nonempty := by
    obtain ⟨t,ht,hbig⟩ := hex
    have h0 : f a = 0 := dist_self _
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.1 hf.continuousOn
      (show K ∈ Icc (f a) (f t) from ⟨h0 ▸ hK.le,hbig⟩)
    exact ⟨s,⟨hs.1,hs.2.trans ht.2⟩,he⟩
  obtain ⟨t,ht,hfirst⟩ := (isCompact_Icc.inter_right (isClosed_eq hf continuous_const)).exists_isLeast hlevel
  have hat : a < t := by
    have hne : t ≠ a := by
      intro he
      have hz : K = 0 := by simpa only [he,f,dist_self] using ht.2.symm
      exact hK.ne' hz
    exact lt_of_le_of_ne ht.1.1 hne.symm
  refine ⟨t,hat,ht.1.2,ht.2,?_⟩
  intro s hs
  by_contra hh
  have h0 : f a = 0 := dist_self _
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hs.1 hf.continuousOn
    (show K ∈ Icc (f a) (f s) from ⟨h0 ▸ hK.le,le_of_not_gt hh⟩)
  have htu := hfirst ⟨⟨hu.1,hu.2.trans (hs.2.le.trans ht.1.2)⟩,he⟩
  exact (not_lt_of_ge (htu.trans hu.2)) hs.2

structure ExitChain {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    (K a b : ℝ) (N : ℕ) where
  time : Fin (N+1) → ℝ
  first : time 0 = a
  last_le : time (Fin.last N) ≤ b
  increasing : StrictMono time
  step : ∀ i : Fin N, dist (γ (time i.succ)) (γ (time i.castSucc)) = K
  before : ∀ (i : Fin N) (s : ℝ), s ∈ Ico (time i.castSucc) (time i.succ) →
    dist (γ s) (γ (time i.castSucc)) < K

def ExitChain.singleton {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    (K : ℝ) {a b : ℝ} (hab : a ≤ b) : ExitChain γ K a b 0 where
  time := fun _ => a
  first := rfl
  last_le := hab
  increasing := by intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
  step := Fin.elim0
  before := Fin.elim0

def ExitChain.snoc {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K a b : ℝ} {N : ℕ} (p : ExitChain γ K a b N) (u : ℝ)
    (hu : p.time (Fin.last N) < u) (hub : u ≤ b)
    (hstep : dist (γ u) (γ (p.time (Fin.last N))) = K)
    (hbefore : ∀ s ∈ Ico (p.time (Fin.last N)) u, dist (γ s) (γ (p.time (Fin.last N))) < K) :
    ExitChain γ K a b (N+1) where
  time := Fin.snoc p.time u
  first := by rw [Fin.snoc_apply_zero,p.first]
  last_le := by rw [Fin.snoc_last]; exact hub
  increasing := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain ⟨j,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa only [Fin.snoc_castSucc,Fin.succ_castSucc] using p.increasing j.castSucc_lt_succ
    · simpa only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] using hu
  step := by
    intro i
    obtain ⟨j,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa only [Fin.snoc_castSucc,Fin.succ_castSucc] using p.step j
    · simpa only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] using hstep
  before := by
    intro i s hs
    obtain ⟨j,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simp only [Fin.snoc_castSucc,Fin.succ_castSucc] at hs ⊢
      exact p.before j s hs
    · simp only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] at hs ⊢
      exact hbefore s hs

theorem fin_step_budget {N : ℕ} (f : Fin (N+1) → ℝ) (A : ℝ)
    (hstep : ∀ i : Fin N, A ≤ f i.succ-f i.castSucc) :
    (N : ℝ)*A ≤ f (Fin.last N)-f 0 := by
  induction N with
  | zero => simp only [Nat.cast_zero,zero_mul,Fin.fin_one_eq_zero,sub_self,le_refl]
  | succ N ih =>
    have hp := ih (fun i => f i.castSucc) (fun i => by
      simpa only [Fin.succ_castSucc] using hstep i.castSucc)
    have hl := hstep (Fin.last N)
    simp only [Fin.succ_last,Fin.castSucc_zero,Nat.cast_succ] at hp hl ⊢
    linarith only [hp,hl]

theorem ExitChain.count_budget {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {K a b : ℝ} {N : ℕ} (p : ExitChain γ K a b N) :
    (N : ℝ)*K ≤ (L : ℝ)*(b-a) := by
  have hs (i : Fin N) : K ≤ (L : ℝ)*p.time i.succ-(L : ℝ)*p.time i.castSucc := by
    have hh := hγ.dist_le_mul (p.time i.succ) (p.time i.castSucc)
    rw [p.step,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (p.increasing i.castSucc_lt_succ).le)] at hh
    simpa only [mul_sub] using hh
  have hh := fin_step_budget (fun i => (L : ℝ)*p.time i) K hs
  rw [p.first] at hh
  have hb := mul_le_mul_of_nonneg_left p.last_le L.coe_nonneg
  linarith only [hh,hb]

/-- The maximal finite first-exit chain stops precisely when the remaining
path stays in the open K-ball of its last mark. -/
theorem exists_exit_marks {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {K a b : ℝ} (hK : 0 < K) (hab : a ≤ b) :
    ∃ N : ℕ, ∃ p : ExitChain γ K a b N,
      (∀ s ∈ Icc (p.time (Fin.last N)) b, dist (γ s) (γ (p.time (Fin.last N))) < K) ∧
      (N : ℝ)*K ≤ (L : ℝ)*(b-a) := by
  classical
  obtain ⟨M,hM⟩ := exists_nat_gt ((L : ℝ)*(b-a)/K)
  let A := (Finset.range (M+1)).filter (fun N => Nonempty (ExitChain γ K a b N))
  have hA : A.Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨ExitChain.singleton γ K hab⟩⟩⟩
  let N := A.max' hA
  have hN := Finset.mem_filter.mp (Finset.max'_mem A hA)
  obtain ⟨p⟩ := hN.2
  refine ⟨N,p,?_,p.count_budget hγ⟩
  by_contra hstop
  push Not at hstop
  obtain ⟨s,hs,hbig⟩ := hstop
  obtain ⟨u,hu,hub,hstep,hbefore⟩ := exists_first_exit γ hγ.continuous hK ⟨s,hs,hbig⟩
  let p' := p.snoc u hu hub hstep hbefore
  have hbudget := p'.count_budget hγ
  have hNM : ((N+1 : ℕ) : ℝ) < M :=
    ((le_div_iff₀ hK).mpr hbudget).trans_lt hM
  have hNMA : N+1 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by exact_mod_cast hNM.trans_le (show (M : ℝ) ≤ M+1 by linarith)),⟨p'⟩⟩
  have hh := Finset.le_max' A (N+1) hNMA
  change N+1 ≤ N at hh
  omega

theorem selected_cut_displacement {X : Type*} [PseudoMetricSpace X]
    {p q z w : X} {K H : ℝ} (hmark : dist z w = K)
    (hp : dist p z ≤ H) (hq : dist q w ≤ H) (hH : H < K/10) :
    K/2 ≤ dist p q ∧ dist p q ≤ 2*K := by
  have hlow := dist_triangle4 z p q w
  have hupp := dist_triangle4 p z w q
  rw [dist_comm z p,hmark] at hlow
  rw [dist_comm w q,hmark] at hupp
  have hH0 := (dist_nonneg (x := p) (y := z)).trans hp
  constructor <;> linarith

structure OccurrenceCuts {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    (K H a b : ℝ) (N : ℕ) where
  marks : ExitChain γ K a b N
  cut : Fin N → ℤ
  after : ∀ i, marks.time i.castSucc < (cut i : ℝ)
  before : ∀ i, (cut i : ℝ) ≤ marks.time i.succ
  terminal : ∀ i s, s ∈ Icc (cut i : ℝ) (marks.time i.succ) →
    dist (γ s) (γ (marks.time i.succ)) ≤ H

theorem ExitChain.time_mem {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K a b : ℝ} {N : ℕ} (p : ExitChain γ K a b N) (i : Fin (N+1)) : p.time i ∈ Icc a b := by
  have hlo := p.increasing.monotone (Fin.zero_le i)
  have hhi := p.increasing.monotone (Fin.le_last i)
  rw [p.first] at hlo
  exact ⟨hlo,hhi.trans p.last_le⟩

theorem OccurrenceCuts.time_mem {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N) (i : Fin N) :
    (p.cut i : ℝ) ∈ Icc a b :=
  ⟨(p.marks.time_mem i.castSucc).1.trans (p.after i).le,
    (p.before i).trans (p.marks.time_mem i.succ).2⟩

theorem OccurrenceCuts.near_mark {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N) (i : Fin N) :
    dist (γ (p.cut i)) (γ (p.marks.time i.succ)) ≤ H :=
  p.terminal i _ ⟨le_rfl,p.before i⟩

theorem OccurrenceCuts.increasing {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N) : StrictMono p.cut := by
  intro i j hij
  have hm := p.marks.increasing.monotone (show i.succ ≤ j.castSucc by exact hij)
  have hc' : (p.cut i : ℝ) < p.cut j := (p.before i).trans_lt (hm.trans_lt (p.after j))
  exact_mod_cast hc'

theorem OccurrenceCuts.displacement {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N) (hH : H < K/10)
    (i j : Fin N) (hij : (j : ℕ) = (i : ℕ)+1) :
    K/2 ≤ dist (γ (p.cut i)) (γ (p.cut j)) ∧ dist (γ (p.cut i)) (γ (p.cut j)) ≤ 2*K := by
  have he : i.succ = j.castSucc := Fin.ext hij.symm
  have hm := p.marks.step j
  rw [← he,dist_comm] at hm
  exact selected_cut_displacement hm (p.near_mark i) (p.near_mark j) hH

theorem OccurrenceCuts.interval_ball {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N) (hHK : H ≤ K)
    (i j : Fin N) (hij : (j : ℕ) = (i : ℕ)+1) {s : ℝ}
    (hs : s ∈ Icc (p.cut i : ℝ) (p.cut j : ℝ)) :
    dist (γ s) (γ (p.marks.time i.succ)) ≤ K := by
  by_cases hb : s ≤ p.marks.time i.succ
  · exact (p.terminal i s ⟨hs.1,hb⟩).trans hHK
  · have he : i.succ = j.castSucc := Fin.ext hij.symm
    have hlo : p.marks.time j.castSucc ≤ s := he ▸ (le_of_not_ge hb)
    have hhi : s ≤ p.marks.time j.succ := hs.2.trans (p.before j)
    rw [he]
    rcases lt_or_eq_of_le hhi with hh | rfl
    · exact (p.marks.before j s ⟨hlo,hh⟩).le
    · exact (p.marks.step j).le

theorem OccurrenceCuts.piece_diameter {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N) (hHK : H ≤ K)
    (i j : Fin N) (hij : (j : ℕ) = (i : ℕ)+1) {s t : ℝ}
    (hs : s ∈ Icc (p.cut i : ℝ) (p.cut j : ℝ))
    (ht : t ∈ Icc (p.cut i : ℝ) (p.cut j : ℝ)) : dist (γ s) (γ t) ≤ 2*K := by
  have h1 := p.interval_ball hHK i j hij hs
  have h2 := p.interval_ball hHK i j hij ht
  have hh := dist_triangle_right (γ s) (γ t) (γ (p.marks.time i.succ))
  linarith only [hh,h1,h2]

theorem OccurrenceCuts.initial_ball {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N)
    (i : Fin N) (hi : (i : ℕ) = 0) {s : ℝ} (hs : s ∈ Icc a (p.cut i : ℝ)) :
    dist (γ s) (γ a) ≤ K := by
  have he : i.castSucc = 0 := Fin.ext hi
  have ht : p.marks.time i.castSucc = a := by rw [he,p.marks.first]
  have hhi := hs.2.trans (p.before i)
  rw [← ht]
  rcases lt_or_eq_of_le hhi with hh | rfl
  · exact (p.marks.before i s ⟨by rw [ht]; exact hs.1,hh⟩).le
  · exact (p.marks.step i).le

theorem OccurrenceCuts.final_ball {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {K H a b : ℝ} {N : ℕ} (p : OccurrenceCuts γ K H a b N) (hHK : H ≤ K)
    (hres : ∀ s ∈ Icc (p.marks.time (Fin.last N)) b,
      dist (γ s) (γ (p.marks.time (Fin.last N))) < K)
    (i : Fin N) (hi : (i : ℕ)+1 = N) {s : ℝ} (hs : s ∈ Icc (p.cut i : ℝ) b) :
    dist (γ s) (γ (p.marks.time (Fin.last N))) ≤ K := by
  have he : i.succ = Fin.last N := Fin.ext hi
  by_cases hh : s ≤ p.marks.time i.succ
  · rw [← he]
    exact (p.terminal i s ⟨hs.1,hh⟩).trans hHK
  · have hlo : p.marks.time (Fin.last N) ≤ s := by rw [← he]; exact le_of_not_ge hh
    exact (hres s ⟨hlo,hs.2⟩).le

structure FinePartition {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    (radius a b : ℝ) (M : ℕ) where
  time : Fin (M+1) → ℝ
  first : time 0 = a
  last : time (Fin.last M) = b
  increasing : StrictMono time
  trace_ball : ∀ (i : Fin M) (s : ℝ), s ∈ Icc (time i.castSucc) (time i.succ) →
    dist (γ s) (γ (time i.castSucc)) ≤ radius
  full_step : ∀ i : Fin M, i.val+1 < M → dist (γ (time i.succ)) (γ (time i.castSucc)) = radius

theorem FinePartition.trace_diameter {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {radius a b : ℝ} {M : ℕ} (p : FinePartition γ radius a b M) (i : Fin M)
    {s t : ℝ} (hs : s ∈ Icc (p.time i.castSucc) (p.time i.succ))
    (ht : t ∈ Icc (p.time i.castSucc) (p.time i.succ)) : dist (γ s) (γ t) ≤ 2*radius := by
  have hh := dist_triangle (γ s) (γ (p.time i.castSucc)) (γ t)
  rw [dist_comm (γ (p.time i.castSucc)) (γ t)] at hh
  linarith only [hh,p.trace_ball i s hs,p.trace_ball i t ht]

theorem FinePartition.time_mem {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {radius a b : ℝ} {M : ℕ} (p : FinePartition γ radius a b M) (i : Fin (M+1)) :
    p.time i ∈ Icc a b := by
  constructor
  · have hh := p.increasing.monotone (Fin.zero_le i)
    rw [p.first] at hh
    exact hh
  · have hh := p.increasing.monotone (Fin.le_last i)
    rw [p.last] at hh
    exact hh

theorem exists_fine_partition {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {radius a b : ℝ} (hr : 0 < radius) (hab : a ≤ b) :
    ∃ M : ℕ, ∃ _p : FinePartition γ radius a b M, (M : ℝ)*radius ≤ (L : ℝ)*(b-a)+radius := by
  classical
  obtain ⟨N,marks,hres,hcount⟩ := exists_exit_marks γ hγ hr hab
  have hfull (i : Fin N) (s : ℝ) (hs : s ∈ Icc (marks.time i.castSucc) (marks.time i.succ)) :
      dist (γ s) (γ (marks.time i.castSucc)) ≤ radius := by
    rcases hs.2.lt_or_eq with hh | hh
    · exact (marks.before i s ⟨hs.1,hh⟩).le
    · rw [hh,marks.step]
  by_cases hend : marks.time (Fin.last N) = b
  · let p : FinePartition γ radius a b N :=
      ⟨marks.time,marks.first,hend,marks.increasing,hfull,(fun i _ => marks.step i)⟩
    exact ⟨N,p,by linarith only [hcount,hr]⟩
  · have hlast : marks.time (Fin.last N) < b := lt_of_le_of_ne marks.last_le hend
    let p : FinePartition γ radius a b (N+1) :=
      { time := Fin.snoc marks.time b
        first := by rw [Fin.snoc_apply_zero,marks.first]
        last := Fin.snoc_last _ _
        increasing := by
          rw [Fin.strictMono_iff_lt_succ]
          intro i
          obtain ⟨j,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
          · simpa only [Fin.snoc_castSucc,Fin.succ_castSucc] using marks.increasing j.castSucc_lt_succ
          · simpa only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] using hlast
        trace_ball := by
          intro i s hs
          obtain ⟨j,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
          · simp only [Fin.snoc_castSucc,Fin.succ_castSucc] at hs ⊢
            exact hfull j s hs
          · simp only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] at hs ⊢
            exact (hres s hs).le
        full_step := by
          intro i hi
          obtain ⟨j,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
          · simpa only [Fin.snoc_castSucc,Fin.succ_castSucc] using marks.step j
          · simp only [Fin.val_last] at hi
            omega }
    refine ⟨N+1,p,?_⟩
    push_cast
    linarith only [hcount]

end AhlbergHoffman.Strict.R415.Geometry
