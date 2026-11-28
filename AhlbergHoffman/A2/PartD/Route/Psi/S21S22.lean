/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability
public import AhlbergHoffman.A2.PartD.Route.GapMassMeasure
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableOrder
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic

/-!
# The cylinder gap and the counting core
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.A2.PartD

private theorem s21_prefix_eq {ω : Config} {u : ℤ × ℤ} {g h : ℕ → ℤ × ℤ} {n : ℕ}
    (hh : h ∈ cyl ω u (pathPrefix g n)) : pathPrefix h n = pathPrefix g n := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [getElem_pathPrefix, getElem_pathPrefix]
  have := hh.2 i (by simpa using hi)
  rwa [getElem_pathPrefix] at this

private theorem s21_mem_cyl_self {ω : Config} {u : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u)
    (n : ℕ) : g ∈ cyl ω u (pathPrefix g n) :=
  ⟨hg, fun i hi => by rw [getElem_pathPrefix]⟩

private theorem s22_endsLT_le {E g h : ℕ → ℤ × ℤ} (H : EndsLT E g h) : EndsLE E g h := by
  rcases H with ⟨h1, _⟩ | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

private theorem s22_total {ω : Config} (hω : IsMetricConfig ω) {E g h : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω (E 0)) (hg : g ∈ rays ω (g 0)) (hh : h ∈ rays ω (h 0)) :
    EndsLE E g h ∨ EndsLE E h g :=
  (endsLE_or_endsLT hω hE hg hh).imp id s22_endsLT_le

private theorem s22_exists_least {α : Type*} (r : α → α → Prop) (s : Finset α)
    (htr : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c)
    (htot : ∀ a ∈ s, ∀ b ∈ s, r a b ∨ r b a) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, r a b := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, by simp, fun b hb => by
      rw [Finset.mem_singleton] at hb; subst hb
      exact (htot b (by simp) b (by simp)).elim id id⟩
  | cons a s ha hs ih =>
    obtain ⟨m, hm, hmin⟩ := ih (fun x hx y hy z hz => htr x (Finset.mem_cons_of_mem hx) y
      (Finset.mem_cons_of_mem hy) z (Finset.mem_cons_of_mem hz))
      (fun x hx y hy => htot x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy))
    rcases htot a (by simp) m (Finset.mem_cons_of_mem hm) with h | h
    · refine ⟨a, by simp, fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact (htot b (by simp) b (by simp)).elim id id
      · exact htr _ (by simp) _ (Finset.mem_cons_of_mem hm) _ (Finset.mem_cons_of_mem hb) h
          (hmin b hb)
    · refine ⟨m, Finset.mem_cons_of_mem hm, fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact h
      · exact hmin b hb

private theorem s22_measurableSet_cut {ω : Config} (u : ℤ × ℤ) (E g : ℕ → ℤ × ℤ) :
    MeasurableSet {g' : ℕ → ℤ × ℤ | g' ∈ rays ω u ∧ EndsLE E g' g} := by
  have h1 : MeasurableSet {g' : ℕ → ℤ × ℤ | EndsLE E g' g} :=
    measurableSet_endsLE_comp (α := ℕ → ℤ × ℤ) (e := fun _ => E) (f := id) (g := fun _ => g)
      measurable_const measurable_id measurable_const
  exact (gapMassM_measurableSet_rays ω u).inter h1

private theorem s22_mass_le_sub {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} {ω : Config} {u : ℤ × ℤ}
    {E g h : ℕ → ℤ × ℤ} (hgh : EndsLE E g h) :
    ((m {g' | g' ∈ rays ω u ∧ EndsLE E g' h ∧ ¬ EndsLE E g' g} : ℝ≥0) : ℝ) =
      cutMass m ω u E h - cutMass m ω u E g := by
  unfold cutMass
  have hsub : {g' : ℕ → ℤ × ℤ | g' ∈ rays ω u ∧ EndsLE E g' g} ⊆
      {g' | g' ∈ rays ω u ∧ EndsLE E g' h} :=
    fun x hx => ⟨hx.1, flowOrd_endsLE_trans hx.2 hgh⟩
  have hd : {g' : ℕ → ℤ × ℤ | g' ∈ rays ω u ∧ EndsLE E g' h} \
      {g' | g' ∈ rays ω u ∧ EndsLE E g' g} =
      {g' | g' ∈ rays ω u ∧ EndsLE E g' h ∧ ¬ EndsLE E g' g} := by
    ext x; simp only [mem_sdiff, mem_ofPred_eq]; tauto
  rw [← hd, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, ← ProbabilityMeasure.measureReal_eq_coe_coeFn,
    ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact measureReal_sdiff hsub (s22_measurableSet_cut u E g)

theorem card_mul_le_of_cellMass_mem_Ioo {ω : Config} (hω : IsMetricConfig ω)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) {E : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω (E 0)) (N : ℕ) (U : ℤ × ℤ) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ cellBlock N U 0) (lo hi : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hlo : ∀ v ∈ A, lo v ∈ rays ω (lo v 0)) (hhi : ∀ v ∈ A, hi v ∈ rays ω (hi v 0))
    (hlh : ∀ v ∈ A, EndsLE E (lo v) (hi v)) (c : ℝ)
    (hmass : ∀ v ∈ A, c ≤
      ((M ω v {g' | g' ∈ rays ω v ∧ EndsLE E g' (hi v) ∧ ¬ EndsLE E g' (lo v)} : ℝ≥0) : ℝ))
    {α ε : ℝ} (hε : 0 ≤ ε)
    (hin : ∀ v ∈ A, cellMass M E N ω U 0 (lo v) ∈ Ioo (α - ε) (α + ε) ∧
      cellMass M E N ω U 0 (hi v) ∈ Ioo (α - ε) (α + ε)) :
    (A.card : ℝ) * c ≤ 2 * ε * (boxFinset N).card := by
  have hK : (0 : ℝ) < (boxFinset N).card := by exact_mod_cast card_boxFinset_pos N
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using by positivity
  have hlt : ∀ v ∈ A, ∀ w ∈ A, EndsLE E (lo v) (lo w) ∨ EndsLE E (lo w) (lo v) := fun v hv w hw =>
    s22_total hω hE (hlo v hv) (hlo w hw)
  have hht : ∀ v ∈ A, ∀ w ∈ A, EndsLE E (hi w) (hi v) ∨ EndsLE E (hi v) (hi w) := fun v hv w hw =>
    s22_total hω hE (hhi w hw) (hhi v hv)
  obtain ⟨vm, hvm, hmin⟩ := s22_exists_least (fun v w : ℤ × ℤ => EndsLE E (lo v) (lo w)) A
    (fun a _ b _ c _ h1 h2 => flowOrd_endsLE_trans h1 h2) hlt hne
  obtain ⟨vM, hvM, hmax⟩ := s22_exists_least (fun v w : ℤ × ℤ => EndsLE E (hi w) (hi v)) A
    (fun a _ b _ c _ h1 h2 => flowOrd_endsLE_trans h2 h1) hht hne
  have hmM : EndsLE E (lo vm) (hi vM) :=
    flowOrd_endsLE_trans (hmin vM hvM) (hlh vM hvM)
  set o := blockOrigin N U 0 with ho
  have hd : ∀ u : ℤ × ℤ, 0 ≤ cutMass (M ω u) ω u E (hi vM) - cutMass (M ω u) ω u E (lo vm) :=
    fun u => sub_nonneg.2 (flowOrd_cutMass_mono hmM)
  have hAv : ∀ v ∈ A, c ≤ cutMass (M ω v) ω v E (hi vM) - cutMass (M ω v) ω v E (lo vm) := by
    intro v hv
    rw [← s22_mass_le_sub hmM]
    refine (hmass v hv).trans ?_
    have hsub : {g' | g' ∈ rays ω v ∧ EndsLE E g' (hi v) ∧ ¬ EndsLE E g' (lo v)} ⊆
        {g' | g' ∈ rays ω v ∧ EndsLE E g' (hi vM) ∧ ¬ EndsLE E g' (lo vm)} := by
      rintro x ⟨hx1, hx2, hx3⟩
      exact ⟨hx1, flowOrd_endsLE_trans hx2 (hmax v hv), fun h =>
        hx3 (flowOrd_endsLE_trans h (hmin v hv))⟩
    exact_mod_cast (M ω v).apply_mono hsub
  have hsum : (A.card : ℝ) * c ≤ ∑ k ∈ boxFinset N,
      (cutMass (M ω (o + k)) ω (o + k) E (hi vM) - cutMass (M ω (o + k)) ω (o + k) E (lo vm)) := by
    have h1 : (A.card : ℝ) * c ≤ ∑ v ∈ A,
        (cutMass (M ω v) ω v E (hi vM) - cutMass (M ω v) ω v E (lo vm)) := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum A _ c hAv
    refine h1.trans ?_
    have h2 : ∑ v ∈ cellBlock N U 0,
        (cutMass (M ω v) ω v E (hi vM) - cutMass (M ω v) ω v E (lo vm)) = ∑ k ∈ boxFinset N,
        (cutMass (M ω (o + k)) ω (o + k) E (hi vM) - cutMass (M ω (o + k)) ω (o + k) E (lo vm)) := by
      unfold cellBlock
      rw [Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
    rw [← h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA fun u _ _ => hd u
  have hL : cellMass M E N ω U 0 (hi vM) - cellMass M E N ω U 0 (lo vm) =
      (∑ k ∈ boxFinset N, (cutMass (M ω (o + k)) ω (o + k) E (hi vM) -
        cutMass (M ω (o + k)) ω (o + k) E (lo vm))) / (boxFinset N).card := by
    unfold cellMass
    rw [← sub_div, Finset.sum_sub_distrib]
  have h3 := (hin vM hvM).2
  have h4 := (hin vm hvm).1
  have h5 : (∑ k ∈ boxFinset N, (cutMass (M ω (o + k)) ω (o + k) E (hi vM) -
        cutMass (M ω (o + k)) ω (o + k) E (lo vm))) / (boxFinset N).card < 2 * ε := by
    rw [← hL]; linarith [h3.2, h4.1]
  rw [div_lt_iff₀ hK] at h5
  nlinarith

theorem endsCCW_gap_of_mem_cyl {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {Em La Ub : ℕ → ℤ × ℤ} (hEm : Em ∈ rays ω u) (hLa : La ∈ rays ω u) (hUb : Ub ∈ rays ω u)
    (hord : EndsCCW Em La Ub) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hgJ : EndsCCW La g Ub)
    {n : ℕ} (hna : pathPrefix g n ≠ pathPrefix La n)
    (hnb : pathPrefix g n ≠ pathPrefix Ub n)
    (hconv : ∀ {g₁ g₂ g₃ : ℕ → ℤ × ℤ}, g₁ ∈ cyl ω u (pathPrefix g n) →
      g₂ ∈ cyl ω u (pathPrefix g n) → g₃ ∈ rays ω u → EndsLE Em g₁ g₃ → EndsLE Em g₃ g₂ →
        g₃ ∈ cyl ω u (pathPrefix g n))
    {g' : ℕ → ℤ × ℤ} (hg' : g' ∈ cyl ω u (pathPrefix g n)) : EndsCCW La g' Ub := by
  have hEm0 := PartB.B09.rays_zero hEm
  have hLa0 := PartB.B09.rays_zero hLa
  have hUb0 := PartB.B09.rays_zero hUb
  have hg'0 := PartB.B09.rays_zero hg'.1
  -- cyclic order consequences
  have hEmLaG : EndsCCW Em La g := by
    have h1 : EndsCCW La g Em := PartA.endsCCW_trans hgJ hord.rotate
    exact h1.rotate.rotate
  have hEmGUb : EndsCCW Em g Ub := by
    have h1 : EndsCCW Ub Em g := PartA.endsCCW_trans hord.rotate.rotate hgJ.rotate.rotate
    exact h1.rotate
  have hLaEm : ¬ Coalesce La Em := fun hc =>
    (PartA.endsCCW_pairwise_ne (flowOrd_first (PartA.coalesce_symmetric hc) hord)).1 rfl
  have hgg : g ∈ cyl ω u (pathPrefix g n) := s21_mem_cyl_self hg n
  -- g' is strictly after La
  have hA : ¬ EndsLE Em g' La := fun hle => by
    have := hconv hg' hgg hLa hle (Or.inr (Or.inr hEmLaG))
    exact hna (s21_prefix_eq this).symm
  have hB : ¬ EndsLE Em Ub g' := fun hle => by
    have := hconv hgg hg' hUb (Or.inr (Or.inr hEmGUb)) hle
    exact hnb (s21_prefix_eq this).symm
  have hC : EndsCCW Em La g' := by
    rcases endsLE_or_endsLT hω hEm0 hg'0 hLa0 with h | ⟨h1, _⟩ | h
    · exact (hA h).elim
    · exact (hLaEm h1).elim
    · exact h
  have hD : EndsCCW Em g' Ub := by
    rcases endsLE_or_endsLT hω hEm0 hUb0 hg'0 with h | ⟨h1, _⟩ | h
    · exact (hB h).elim
    · exact ((PartA.endsCCW_pairwise_ne (flowOrd_third h1 hC)).2.2 rfl).elim
    · exact h
  exact PartB.Transfer.endsCCW_trans_at_cut hC hD

end AhlbergHoffman.A2.PartD
