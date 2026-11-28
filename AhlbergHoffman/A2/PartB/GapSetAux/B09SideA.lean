/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic

/-!
# Inward cofinality at the lower end

Pathwise argument: a sequence of interior rays converging in prefixes to `G_a(x)` is eventually
below a fixed interior end `g'`. The maximum of a small cylinder around `G_a(v)` lies below `g'`;
the maximum case of the transfer lemma, interval trapping at the root `x`, and prefix convergence
force a prefix limit to equal `G_a(x)`, contradicting the transfer lemma.
-/

@[expose] public section

open Filter Set
open scoped Topology
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.B09

theorem sideA {ω : Config} (hω : IsMetricConfig ω) (gd : GapData ω)
    (hA22 : ∀ {g₁ g₂ g₃ : ℕ → ℤ × ℤ}, g₁ ∈ rays ω (g₁ 0) → g₂ ∈ rays ω (g₂ 0) →
      g₃ ∈ rays ω (g₃ 0) → ¬ Coalesce g₁ g₂ → ¬ Coalesce g₂ g₃ → ¬ Coalesce g₁ g₃ →
        EndsCCW g₁ g₂ g₃ ∨ EndsCCW g₁ g₃ g₂)
    (hB3 : ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (gd.L v) m → ¬ AgreeUpTo h (gd.U v) m → ¬ AgreeUpTo h (gd.E v) m →
      EndsIcc (gd.L v) (gd.U v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (gd.E v) h' h) →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (gd.E v) ∨ EndsCCW (gd.E v) h k)
    (hB8 : ∀ (v : ℤ × ℤ) (m : ℕ), (∃ g ∈ rays ω v, EndsCCW (gd.L v) g (gd.H v)) →
      ∃ g ∈ rays ω v, EndsCCW (gd.L v) g (gd.H v) ∧ AgreeUpTo g (gd.L v) m)
    {x : ℤ × ℤ} {gs : ℕ → ℕ → ℤ × ℤ} (hgs : ∀ n, gs n ∈ rays ω x ∧ EndsCCW (gd.L x) (gs n) (gd.H x))
    {g' : ℕ → ℤ × ℤ} (hg' : g' ∈ rays ω (g' 0))
    (hg'i : EndsCCW (gd.L (g' 0)) g' (gd.H (g' 0)))
    (hlim : Tendsto gs atTop (𝓝 (gd.L x))) :
    ∀ᶠ n in atTop, EndsCCW (gd.L x) (gs n) g' := by
  classical
  generalize hv : g' 0 = v at hg' hg'i
  by_contra hev
  have hfreq : ∃ᶠ n in atTop, ¬ EndsCCW (gd.L x) (gs n) g' := not_eventually.1 hev
  -- order facts at `v`
  have hg'E : EndsCCW (gd.L v) g' (gd.E v) := gd.gE hg'i
  have hg'U : EndsCCW (gd.L v) g' (gd.U v) := gd.gU hg'i
  have hLv := gd.hLr v
  have hEv := gd.hEr v
  have hUv := gd.hUr v
  have hne1 := PartA.endsCCW_pairwise_ne hg'E
  obtain ⟨m1, hm1⟩ := exists_not_agreeUpTo hne1.1.symm
  obtain ⟨m2, hm2⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne (gd.hLUE v)).2.2.symm
  set m := max m1 m2 with hmdef
  have hg'nm : ¬ AgreeUpTo g' (gd.L v) m := hm1 m (le_max_left _ _)
  have hEnm : ¬ AgreeUpTo (gd.E v) (gd.L v) m := hm2 m (le_max_right _ _)
  have hLEnm : ¬ AgreeUpTo (gd.L v) (gd.E v) m := fun h => hEnm (agreeUpTo_symm h)
  -- an interior ray in the cylinder, and the cylinder maximum
  obtain ⟨g, hgr, hgi, hgA⟩ := hB8 v m ⟨g', hg', hg'i⟩
  obtain ⟨a, -, ha⟩ := Transfer.exists_measurable_cylinder_extremum true v (gd.L v) m
  obtain ⟨hkr, hkA, hkmax⟩ := ha ω hω ⟨g, hgr, hgA⟩
  set k := a ω with hkdef
  have hkmax' : ∀ b ∈ rays ω v, AgreeUpTo b (gd.L v) m → rayCode b ≤ rayCode k := by
    intro b hb hbA
    simpa using hkmax b hb hbA
  have hELg : EndsCCW (gd.E v) (gd.L v) g := (gd.gE hgi).rotate.rotate
  have hLg : rayCode (gd.L v) < rayCode g :=
    (Transfer.endsCCW_cylinder_iff_rayCode_lt hω hEv hLv hgr (agreeUpTo_symm hgA) hLEnm).1 hELg
  have hLk : rayCode (gd.L v) < rayCode k := lt_of_lt_of_le hLg (hkmax' g hgr hgA)
  have hELk : EndsCCW (gd.E v) (gd.L v) k :=
    (Transfer.endsCCW_cylinder_iff_rayCode_lt hω hEv hLv hkr (agreeUpTo_symm hkA) hLEnm).2 hLk
  -- `k` lies below `g'`
  have hEg'L : EndsCCW (gd.E v) (gd.L v) g' := hg'E.rotate.rotate
  have hkg'ne : k ≠ g' := fun h => hg'nm (h ▸ hkA)
  have hEkne : gd.E v ≠ k := fun h => hEnm (by
    rw [h]; exact hkA)
  have hEg'ne : gd.E v ≠ g' := (PartA.endsCCW_pairwise_ne hg'E).2.1.symm
  have hnc : ∀ {p q : ℕ → ℤ × ℤ}, p ∈ rays ω v → q ∈ rays ω v → p ≠ q → ¬ Coalesce p q :=
    fun hp hq hpq hc => hpq (eq_of_coalesce_of_mem_rays hω hp hq hc)
  have hEkg' : EndsCCW (gd.E v) k g' := by
    rcases hA22 (rays_zero hEv) (rays_zero hkr) (rays_zero hg') (hnc hEv hkr hEkne)
      (hnc hkr hg' hkg'ne) (hnc hEv hg' hEg'ne) with h | h
    · exact h
    · exfalso
      have hLg'k : EndsCCW (gd.L v) g' k := Transfer.endsCCW_trans_at_cut hEg'L h
      exact hg'nm (CornerAux.agreeUpTo_of_endsCCW hω hEv hLv hg' hkr hELk (agreeUpTo_symm hkA)
        hLEnm hLg'k |> agreeUpTo_symm)
  have hLkg' : EndsCCW (gd.L v) k g' := Transfer.endsCCW_trans_at_cut hELk hEkg'
  have hLkU : EndsCCW (gd.L v) k (gd.U v) := endsCCW_trans_cut hLkg' hg'U
  -- the transfer lemma at `k`
  obtain ⟨m3, hm3⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne hELk).2.1
  obtain ⟨m4, hm4⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne hLkU).2.1
  obtain ⟨m5, hm5⟩ := exists_not_agreeUpTo (PartA.endsCCW_pairwise_ne hELk).2.2.symm
  set M := max m (max m3 (max m4 m5)) with hMdef
  have hMm : m ≤ M := le_max_left _ _
  have hn1 : ¬ AgreeUpTo k (gd.L v) M := fun h => hm3 M (by omega) (agreeUpTo_symm h)
  have hn2 : ¬ AgreeUpTo k (gd.U v) M := hm4 M (by omega)
  have hn3 : ¬ AgreeUpTo k (gd.E v) M := hm5 M (by omega)
  have hmin : ∀ h' ∈ rays ω v, AgreeUpTo h' k M → h' = k ∨ EndsCCW (gd.E v) h' k := by
    intro h' hh' hh'A
    have hh'k : AgreeUpTo h' k m := agreeUpTo_mono hh'A hMm
    have hh'L : AgreeUpTo h' (gd.L v) m := agreeUpTo_trans hh'k hkA
    by_cases heq : h' = k
    · exact Or.inl heq
    · right
      have hle := hkmax' h' hh' hh'L
      have hlt : rayCode h' < rayCode k := by
        refine lt_of_le_of_ne hle fun hc => heq ?_
        exact GapSetAux.eq_of_rayCode_eq_of_mem_rays hω hh' hkr hc
      have hcut : ¬ AgreeUpTo h' (gd.E v) m := fun h => hEnm
        (agreeUpTo_trans (agreeUpTo_symm h) hh'L)
      exact (Transfer.endsCCW_cylinder_iff_rayCode_lt hω hEv hh' hkr hh'k hcut).2 hlt
  obtain ⟨ks, hks⟩ := CornerAux.exists_geodesicPrefixLimit hω (x := x) hkr
  have hB3out := hB3 v x M k hkr hn1 hn2 hn3 (Or.inr (Or.inr hLkU)) hmin ks hks
  have hksr : ks ∈ rays ω x := Transfer.mem_rays_of_prefixLimit hks
  -- transport of `k < g'` to the root `x`
  have hLkg'x : EndsCCW (gd.L x) k g' := (PartA.endsCCW_congr_coalesce_aux (gd.hLco v x)).1 hLkg'
  have hLxne : gd.L x ≠ gd.E x := (PartA.endsCCW_pairwise_ne (gd.hLUE x)).2.2
  obtain ⟨mx, hmx⟩ := exists_not_agreeUpTo hLxne
  have hncLg' : ¬ Coalesce (gd.L x) g' := by
    intro hc
    have : Coalesce (gd.L v) g' := PartA.coalesce_trans (gd.hLco v x) hc
    exact not_coalesce_outer hω hg' hLv hg'i.rotate (PartA.coalesce_symmetric this)
  -- the prefix limit equals `G_a(x)`
  have hkseq : ks = gd.L x := by
    refine eq_of_forall_agreeUpTo fun m'' => ?_
    obtain ⟨n, hn1', hn2'⟩ := (((eventually_agreeUpTo_of_tendsto (m := max m'' mx) hlim)).and_frequently
      hfreq).exists
    have hgsr := (hgs n).1
    have hgsi := (hgs n).2
    have hLgsE : EndsCCW (gd.L x) (gs n) (gd.E x) := gd.gE hgsi
    have hLks : EndsCCW (gd.L x) k (gs n) := by
      by_cases hco : Coalesce (gs n) g'
      · exact ((PartA.endsCCW_congr_coalesce_aux (PartA.coalesce_symmetric hco)).1
          hLkg'x.rotate.rotate).rotate
      · have hn_ne1 : ¬ Coalesce (gd.L x) (gs n) := fun hc => by
          exact not_coalesce_outer hω hgsr (gd.hLr x) hgsi.rotate (PartA.coalesce_symmetric hc)
        rcases hA22 (rays_zero (gd.hLr x)) (rays_zero hgsr) (rays_zero hg') hn_ne1 hco hncLg' with h | h
        · exact absurd h hn2'
        · exact endsCCW_trans_cut hLkg'x h
    have htrap := Transfer.prefixLimit_in_endInterval hω (gd.hLr x) hgsr
      hLgsE.rotate (hkr) hLks hks
    have hM : AgreeUpTo (gs n) (gd.L x) m'' := agreeUpTo_mono hn1' (le_max_left _ _)
    rcases htrap with h | h | h
    · have := eq_of_coalesce_of_mem_rays hω hksr (gd.hLr x) h
      rw [this]
      exact fun i _ => rfl
    · have := eq_of_coalesce_of_mem_rays hω hksr hgsr h
      rw [this]
      exact hM
    · have hcut : ¬ AgreeUpTo (gd.L x) (gd.E x) (max m'' mx) := hmx _ (le_max_right _ _)
      have := CornerAux.agreeUpTo_of_endsCCW hω (gd.hEr x) (gd.hLr x) hksr hgsr
        hLgsE.rotate.rotate (agreeUpTo_symm hn1') hcut h
      exact agreeUpTo_mono (agreeUpTo_symm this) (le_max_left _ _)
  rcases hB3out with h | h | h
  · rw [hkseq] at h
    exact not_coalesce_outer hω hkr hLv hLkg'.rotate
      (PartA.coalesce_symmetric (PartA.coalesce_trans (gd.hLco v x) h))
  · rw [hkseq] at h
    exact not_coalesce_outer hω hLv hEv hg'E (PartA.coalesce_trans (gd.hLco v x) h)
  · rw [hkseq] at h
    have h2 : EndsCCW (gd.L v) (gd.E v) k :=
      (PartA.endsCCW_congr_coalesce_aux (gd.hLco x v)).1 h.rotate.rotate
    exact hELk.not_swap h2.rotate

end AhlbergHoffman.A2.PartB.B09
