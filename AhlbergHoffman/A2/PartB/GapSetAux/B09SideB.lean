/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic

/-!
# Inward cofinality at the upper end

The mirror image of the lower-end argument: the minimum of a small cylinder around `G_b(v)`
lies above `g'`, and the minimum case of the transfer lemma replaces the maximum case.
-/

@[expose] public section

open Filter Set
open scoped Topology
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.B09

theorem sideB {ω : Config} (hω : IsMetricConfig ω) (gd : GapData ω)
    (hA22 : ∀ {g₁ g₂ g₃ : ℕ → ℤ × ℤ}, g₁ ∈ rays ω (g₁ 0) → g₂ ∈ rays ω (g₂ 0) →
      g₃ ∈ rays ω (g₃ 0) → ¬ Coalesce g₁ g₂ → ¬ Coalesce g₂ g₃ → ¬ Coalesce g₁ g₃ →
        EndsCCW g₁ g₂ g₃ ∨ EndsCCW g₁ g₃ g₂)
    (hB2 : ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (gd.L v) m → ¬ AgreeUpTo h (gd.U v) m → ¬ AgreeUpTo h (gd.E v) m →
      EndsIcc (gd.L v) (gd.U v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (gd.E v) h h') →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (gd.E v) ∨ EndsCCW (gd.E v) k h)
    (hB8 : ∀ (v : ℤ × ℤ) (m : ℕ), (∃ g ∈ rays ω v, EndsCCW (gd.L v) g (gd.H v)) →
      ∃ g ∈ rays ω v, EndsCCW (gd.L v) g (gd.H v) ∧ AgreeUpTo g (gd.H v) m)
    {x : ℤ × ℤ} {gs : ℕ → ℕ → ℤ × ℤ} (hgs : ∀ n, gs n ∈ rays ω x ∧ EndsCCW (gd.L x) (gs n) (gd.H x))
    {g' : ℕ → ℤ × ℤ} (hg' : g' ∈ rays ω (g' 0))
    (hg'i : EndsCCW (gd.L (g' 0)) g' (gd.H (g' 0)))
    (hlim : Tendsto gs atTop (𝓝 (gd.H x))) :
    ∀ᶠ n in atTop, EndsCCW g' (gs n) (gd.H x) := by
  classical
  generalize hv : g' 0 = v at hg' hg'i
  by_contra hev
  have hfreq : ∃ᶠ n in atTop, ¬ EndsCCW g' (gs n) (gd.H x) := not_eventually.1 hev
  have hLv := gd.hLr v
  have hEv := gd.hEr v
  have hHv := gd.hHr v
  have hlhe := gd.lhe v
  have hg'E : EndsCCW (gd.L v) g' (gd.E v) := gd.gE hg'i
  have hEg'H : EndsCCW (gd.E v) g' (gd.H v) :=
    (Transfer.endsCCW_trans_at_cut hg'i hlhe).rotate.rotate
  have hEg'L : EndsCCW (gd.E v) (gd.L v) g' := hg'E.rotate.rotate
  obtain ⟨m1, hm1⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne hg'i).2.1
  obtain ⟨m2, hm2⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne hlhe).2.1.symm
  set m := max m1 m2 with hmdef
  have hg'nm : ¬ AgreeUpTo g' (gd.H v) m := hm1 m (le_max_left _ _)
  have hEnm : ¬ AgreeUpTo (gd.E v) (gd.H v) m := hm2 m (le_max_right _ _)
  obtain ⟨g, hgr, hgi, hgA⟩ := hB8 v m ⟨g', hg', hg'i⟩
  obtain ⟨a, -, ha⟩ := Transfer.exists_measurable_cylinder_extremum false v (gd.H v) m
  obtain ⟨hkr, hkA, hkmin⟩ := ha ω hω ⟨g, hgr, hgA⟩
  set k := a ω with hkdef
  have hkmin' : ∀ b ∈ rays ω v, AgreeUpTo b (gd.H v) m → rayCode k ≤ rayCode b := by
    intro b hb hbA
    simpa using hkmin b hb hbA
  have hEgH : EndsCCW (gd.E v) g (gd.H v) :=
    (Transfer.endsCCW_trans_at_cut hgi hlhe).rotate.rotate
  have hgcut : ¬ AgreeUpTo g (gd.E v) m := fun h => hEnm (agreeUpTo_trans (agreeUpTo_symm h) hgA)
  have hkcut : ¬ AgreeUpTo k (gd.E v) m := fun h => hEnm (agreeUpTo_trans (agreeUpTo_symm h) hkA)
  have hgH : rayCode g < rayCode (gd.H v) :=
    (Transfer.endsCCW_cylinder_iff_rayCode_lt hω hEv hgr hHv hgA hgcut).1 hEgH
  have hkH : rayCode k < rayCode (gd.H v) := lt_of_le_of_lt (hkmin' g hgr hgA) hgH
  have hEkH : EndsCCW (gd.E v) k (gd.H v) :=
    (Transfer.endsCCW_cylinder_iff_rayCode_lt hω hEv hkr hHv hkA hkcut).2 hkH
  have hkg'ne : k ≠ g' := fun h => hg'nm (h ▸ hkA)
  have hEkne : gd.E v ≠ k := (PartA.endsCCW_pairwise_ne hEkH).1
  have hEg'ne : gd.E v ≠ g' := (PartA.endsCCW_pairwise_ne hg'E).2.1.symm
  have hnc : ∀ {p q : ℕ → ℤ × ℤ}, p ∈ rays ω v → q ∈ rays ω v → p ≠ q → ¬ Coalesce p q :=
    fun hp hq hpq hc => hpq (eq_of_coalesce_of_mem_rays hω hp hq hc)
  have hEg'k : EndsCCW (gd.E v) g' k := by
    rcases hA22 (rays_zero hEv) (rays_zero hkr) (rays_zero hg') (hnc hEv hkr hEkne)
      (hnc hkr hg' hkg'ne) (hnc hEv hg' hEg'ne) with h | h
    · exfalso
      have hkg'H : EndsCCW k g' (gd.H v) := Transfer.endsCCW_trans_at_cut h hEg'H
      have := CornerAux.agreeUpTo_of_endsCCW hω hEv hkr hg' hHv hEkH hkA hkcut hkg'H
      exact hg'nm (agreeUpTo_trans (agreeUpTo_symm this) hkA)
    · exact h
  have hELk : EndsCCW (gd.E v) (gd.L v) k := endsCCW_trans_cut hEg'L hEg'k
  have hLg'k : EndsCCW (gd.L v) g' k := Transfer.endsCCW_trans_at_cut hEg'L hEg'k
  have hLkH : EndsCCW (gd.L v) k (gd.H v) := Transfer.endsCCW_trans_at_cut hELk hEkH
  have hg'kH : EndsCCW g' k (gd.H v) := Transfer.endsCCW_trans_at_cut hLg'k hLkH
  have hLkU : EndsCCW (gd.L v) k (gd.U v) := by
    rcases gd.hLHU v with h | h
    · exact endsCCW_trans_cut hLkH h
    · rw [← h]; exact hLkH
  -- the transfer lemma at `k`
  obtain ⟨m3, hm3⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne hELk).2.1
  obtain ⟨m4, hm4⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne hLkU).2.1
  obtain ⟨m5, hm5⟩ := exists_not_agreeUpTo hEkne
  set M := max m (max m3 (max m4 m5)) with hMdef
  have hMm : m ≤ M := le_max_left _ _
  have hn1 : ¬ AgreeUpTo k (gd.L v) M := fun h => hm3 M (by omega) (agreeUpTo_symm h)
  have hn2 : ¬ AgreeUpTo k (gd.U v) M := hm4 M (by omega)
  have hn3 : ¬ AgreeUpTo k (gd.E v) M := fun h => hm5 M (by omega) (agreeUpTo_symm h)
  have hmin : ∀ h' ∈ rays ω v, AgreeUpTo h' k M → h' = k ∨ EndsCCW (gd.E v) k h' := by
    intro h' hh' hh'A
    have hkh' : AgreeUpTo k h' m := agreeUpTo_symm (agreeUpTo_mono hh'A hMm)
    have hh'H : AgreeUpTo h' (gd.H v) m := agreeUpTo_trans (agreeUpTo_symm hkh') hkA
    by_cases heq : h' = k
    · exact Or.inl heq
    · right
      have hle := hkmin' h' hh' hh'H
      have hlt : rayCode k < rayCode h' := by
        refine lt_of_le_of_ne hle fun hc => heq ?_
        exact (GapSetAux.eq_of_rayCode_eq_of_mem_rays hω hkr hh' hc).symm
      exact (Transfer.endsCCW_cylinder_iff_rayCode_lt hω hEv hkr hh' hkh' hkcut).2 hlt
  obtain ⟨ks, hks⟩ := CornerAux.exists_geodesicPrefixLimit hω (x := x) hkr
  have hB2out := hB2 v x M k hkr hn1 hn2 hn3 (Or.inr (Or.inr hLkU)) hmin ks hks
  have hksr : ks ∈ rays ω x := Transfer.mem_rays_of_prefixLimit hks
  have hg'kHx : EndsCCW g' k (gd.H x) :=
    ((PartA.endsCCW_congr_coalesce_aux (gd.hHco v x)).1 hg'kH.rotate.rotate).rotate
  have hHxne : gd.H x ≠ gd.E x := (PartA.endsCCW_pairwise_ne (gd.lhe x)).2.1
  obtain ⟨mx, hmx⟩ := exists_not_agreeUpTo hHxne
  have hncg'H : ¬ Coalesce g' (gd.H x) := by
    intro hc
    have : Coalesce g' (gd.H v) := PartA.coalesce_trans hc (gd.hHco x v)
    exact not_coalesce_outer hω hHv hg' hg'i.rotate.rotate (PartA.coalesce_symmetric this)
  have hkseq : ks = gd.H x := by
    refine eq_of_forall_agreeUpTo fun m'' => ?_
    obtain ⟨n, hn1', hn2'⟩ := (((eventually_agreeUpTo_of_tendsto (m := max m'' mx) hlim)).and_frequently
      hfreq).exists
    have hgsr := (hgs n).1
    have hgsi := (hgs n).2
    have hgsHE : EndsCCW (gd.L x) (gs n) (gd.E x) := gd.gE hgsi
    have hgHE : EndsCCW (gs n) (gd.H x) (gd.E x) := Transfer.endsCCW_trans_at_cut hgsi (gd.lhe x)
    have hbetween : EndsCCW (gs n) k (gd.H x) := by
      by_cases hco : Coalesce (gs n) g'
      · exact (PartA.endsCCW_congr_coalesce_aux (PartA.coalesce_symmetric hco)).1 hg'kHx
      · have hn_ne : ¬ Coalesce (gs n) (gd.H x) := fun hc =>
          not_coalesce_outer hω (gd.hHr x) hgsr hgsi.rotate.rotate (PartA.coalesce_symmetric hc)
        rcases hA22 (rays_zero hg') (rays_zero hgsr) (rays_zero (gd.hHr x))
          (fun hc => hco (PartA.coalesce_symmetric hc)) hn_ne hncg'H with h | h
        · exact absurd h hn2'
        · have h1 : EndsCCW (gd.H x) (gs n) g' := h.rotate
          have h2 : EndsCCW (gd.H x) g' k := hg'kHx.rotate.rotate
          exact (endsCCW_trans_cut h1 h2).rotate
    have htrap := Transfer.prefixLimit_in_endInterval hω hgsr (gd.hHr x)
      hgHE.rotate hkr hbetween hks
    have hM : AgreeUpTo (gs n) (gd.H x) m'' := agreeUpTo_mono hn1' (le_max_left _ _)
    rcases htrap with h | h | h
    · have := eq_of_coalesce_of_mem_rays hω hksr hgsr h
      rw [this]
      exact hM
    · have := eq_of_coalesce_of_mem_rays hω hksr (gd.hHr x) h
      rw [this]
      exact fun i _ => rfl
    · have hcut : ¬ AgreeUpTo (gs n) (gd.E x) (max m'' mx) := fun h' =>
        hmx _ (le_max_right _ _) (agreeUpTo_trans (agreeUpTo_symm hn1') h')
      have := CornerAux.agreeUpTo_of_endsCCW hω (gd.hEr x) hgsr hksr (gd.hHr x)
        hgHE.rotate.rotate hn1' hcut h
      exact agreeUpTo_mono (agreeUpTo_trans (agreeUpTo_symm this) hn1') (le_max_left _ _)
  rcases hB2out with h | h | h
  · rw [hkseq] at h
    exact not_coalesce_outer hω hHv hkr hLkH.rotate.rotate (PartA.coalesce_trans (gd.hHco v x) h)
  · rw [hkseq] at h
    exact not_coalesce_outer hω hEv hHv hlhe.rotate.rotate
      (PartA.coalesce_symmetric (PartA.coalesce_trans (gd.hHco v x) h))
  · rw [hkseq] at h
    have h2 : EndsCCW (gd.H v) k (gd.E v) :=
      (PartA.endsCCW_congr_coalesce_aux (gd.hHco x v)).1 h.rotate
    exact hEkH.not_swap h2.rotate.rotate

end AhlbergHoffman.A2.PartB.B09
