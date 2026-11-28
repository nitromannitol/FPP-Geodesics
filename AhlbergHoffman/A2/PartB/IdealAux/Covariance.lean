/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.RootedSelection
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Covariance of the rooted sector infimum

Translation preserves the codes of rooted rays. Two selections with the lower-bound
and finite-prefix approximation properties therefore agree after translation. All
countably many translates of their Borel-version equality events are retained.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem mem_rays_latticeShift_iff (z : ℤ × ℤ) (ω : Config)
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    g ∈ rays (latticeShift z ω) x ↔ (fun n => g n + z) ∈ rays ω (x + z) := by
  simpa only [R418.envAct, ← latticeShift_eq_shift] using
    R418.Trap.mem_rays_envAct_iff z ω x g

theorem endsCCW_iff_treeSBtw_of_mem_rays {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b c : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hc : c ∈ rays ω x) :
    EndsCCW a b c ↔ TreeSBtw a b c := by
  have hsame (f g : ℕ → ℤ × ℤ) : ¬ TreeSBtw f g f := by
    rintro (⟨h₁, h₂⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · exact lt_asymm h₁ h₂
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  by_cases hab : a = b
  · subst b
    have hend : ¬ EndsCCW a a c := fun h => h.not_swap h.rotate
    have ht : ¬ TreeSBtw a a c := fun h => hsame a c
      ((cyc_rotate (rayCode a) (rayCode a) (rayCode c)).1 h)
    exact iff_of_false hend ht
  by_cases hbc : b = c
  · subst c
    have hend : ¬ EndsCCW a b b := fun h => h.not_swap h
    have ht : ¬ TreeSBtw a b b := fun h => hsame b a ((cyc_rotate (rayCode b) (rayCode b) (rayCode a)).1
      ((cyc_rotate (rayCode a) (rayCode b) (rayCode b)).1 h))
    exact iff_of_false hend ht
  by_cases hac : a = c
  · subst c
    exact iff_of_false PartA.not_endsCCW_same (hsame a b)
  exact PartC.endsCCW_iff_treeSBtw hω ha hb hc hab hbc hac

/-- Rooted end order is invariant under a simultaneous lattice translation. -/
theorem endsCCW_add_iff {ω : Config} {z x : ℤ × ℤ}
    (hω : IsMetricConfig ω) (hshift : IsMetricConfig (latticeShift z ω))
    {a b c : ℕ → ℤ × ℤ}
    (ha : a ∈ rays (latticeShift z ω) x)
    (hb : b ∈ rays (latticeShift z ω) x)
    (hc : c ∈ rays (latticeShift z ω) x) :
    EndsCCW (fun n => a n + z) (fun n => b n + z) (fun n => c n + z) ↔
      EndsCCW a b c := by
  rw [endsCCW_iff_treeSBtw_of_mem_rays hω
    ((mem_rays_latticeShift_iff z ω x a).1 ha)
    ((mem_rays_latticeShift_iff z ω x b).1 hb)
    ((mem_rays_latticeShift_iff z ω x c).1 hc),
    endsCCW_iff_treeSBtw_of_mem_rays hshift ha hb hc]
  simp only [TreeSBtw, rayCode_add]

theorem eq_or_endsCCW_add_iff {ω : Config} {z x : ℤ × ℤ}
    (hω : IsMetricConfig ω) (hshift : IsMetricConfig (latticeShift z ω))
    {E a b : ℕ → ℤ × ℤ}
    (hE : E ∈ rays (latticeShift z ω) x)
    (ha : a ∈ rays (latticeShift z ω) x)
    (hb : b ∈ rays (latticeShift z ω) x) :
    ((fun n => a n + z) = (fun n => b n + z) ∨
      EndsCCW (fun n => E n + z) (fun n => a n + z) (fun n => b n + z)) ↔
      a = b ∨ EndsCCW E a b := by
  rw [endsCCW_add_iff hω hshift hE ha hb]
  have heq : ((fun n => a n + z) = (fun n => b n + z)) ↔ a = b := by
    constructor
    · intro h
      exact funext fun n => add_right_cancel (congrFun h n)
    · rintro rfl
      rfl
  rw [heq]

/-- Translation carries one prefix-approximated rooted infimum to the other. -/
theorem rooted_infima_add_eq {ω : Config} {z x : ℤ × ℤ}
    (hω : IsMetricConfig ω) (hshift : IsMetricConfig (latticeShift z ω))
    {𝒰 : Config → Set (ℕ → ℤ × ℤ)}
    (hcov : ∀ g : ℕ → ℤ × ℤ,
      g ∈ 𝒰 (latticeShift z ω) ↔ (fun n => g n + z) ∈ 𝒰 ω)
    {E a : ℕ → ℤ × ℤ} {b : ℕ → ℤ × ℤ}
    (hE : E ∈ rays (latticeShift z ω) x)
    (ha : a ∈ rays (latticeShift z ω) x) (hb : b ∈ rays ω (x + z))
    (haE : a ≠ E) (hbE : b ≠ fun n => E n + z)
    (happa : ∀ m, ∃ g ∈ 𝒰 (latticeShift z ω),
      g ∈ rays (latticeShift z ω) x ∧ AgreeUpTo g a m)
    (happb : ∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω (x + z) ∧ AgreeUpTo g b m)
    (hlowera : ∀ g ∈ 𝒰 (latticeShift z ω), g ∈ rays (latticeShift z ω) x →
      a = g ∨ EndsCCW E a g)
    (hlowerb : ∀ g ∈ 𝒰 ω, g ∈ rays ω (x + z) →
      b = g ∨ EndsCCW (fun n => E n + z) b g) :
    (fun n => a n + z) = b := by
  have hEa := (mem_rays_latticeShift_iff z ω x E).1 hE
  have haa := (mem_rays_latticeShift_iff z ω x a).1 ha
  have haaE : (fun n => a n + z) ≠ (fun n => E n + z) := by
    intro he
    exact haE (funext fun n => add_right_cancel (congrFun he n))
  have happa' (m : ℕ) : ∃ g ∈ 𝒰 ω, g ∈ rays ω (x + z) ∧
      AgreeUpTo g (fun n => a n + z) m := by
    obtain ⟨g, hgU, hg, hga⟩ := happa m
    exact ⟨fun n => g n + z, (hcov g).1 hgU,
      (mem_rays_latticeShift_iff z ω x g).1 hg,
      fun i hi => congrArg (fun v => v + z) (hga i hi)⟩
  have hlowera' (g : ℕ → ℤ × ℤ) (hgU : g ∈ 𝒰 ω) (hg : g ∈ rays ω (x + z)) :
      (fun n => a n + z) = g ∨ EndsCCW (fun n => E n + z) (fun n => a n + z) g := by
    let g' : ℕ → ℤ × ℤ := fun n => g n - z
    have hg'eq : (fun n => g' n + z) = g := funext fun n => sub_add_cancel _ _
    have hg' : g' ∈ rays (latticeShift z ω) x :=
      (mem_rays_latticeShift_iff z ω x g').2 (hg'eq.symm ▸ hg)
    have hg'U : g' ∈ 𝒰 (latticeShift z ω) := (hcov g').2 (hg'eq.symm ▸ hgU)
    have h := (eq_or_endsCCW_add_iff hω hshift hE ha hg').2 (hlowera g' hg'U hg')
    rwa [hg'eq] at h
  exact rooted_infimum_unique
    (cut_lower_bound_of_prefix_approx hω hEa haa hb hbE (𝒰 ω) happb hlowera')
    (cut_lower_bound_of_prefix_approx hω hEa hb haa haaE (𝒰 ω) happa' hlowerb)

/-- The full-sector rooted infimum has a Borel, almost surely covariant family version.
The pathwise reference order is the input supplied by the comparison lemma. -/
theorem exists_measurable_covariant_sector_infima (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {FL FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hEm : Measurable FE)
    (hrefs : ∀ᵐ ω ∂P, ∀ x, FL ω x ∈ rays ω x ∧ FU ω x ∈ rays ω x ∧ FE ω x ∈ rays ω x)
    (hext : ∀ᵐ ω ∂P, ∀ x, EndsCCW (FU ω x) (FE ω x) (FL ω x))
    (hEc : ∀ᵐ ω ∂P, ∀ x z, FE (latticeShift z ω) x = fun n => FE ω (x + z) n - z)
    {𝒰 : Config → Set (ℕ → ℤ × ℤ)}
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (hcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ),
      g ∈ 𝒰 (latticeShift z ω) ↔ (fun n => g n + z) ∈ 𝒰 ω)
    (hsub : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω,
      g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (hnonempty : ∀ᵐ ω ∂P, ∀ x, ∃ g ∈ 𝒰 ω, g ∈ rays ω x) :
    ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, Measurable G ∧
      (∀ᵐ ω ∂P, ∀ x z, G (latticeShift z ω) x = fun n => G ω (x + z) n - z) ∧
      ∀ᵐ ω ∂P, ∀ x,
        G ω x ∈ rays ω x ∧ EndsIcc (FL ω x) (FU ω x) (G ω x) ∧
        (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
        (∀ g ∈ 𝒰 ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
        ∀ h ∈ rays ω x, EndsIcc (FL ω x) (FU ω x) h →
          (∀ g ∈ 𝒰 ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
          h = G ω x ∨ EndsCCW (FE ω x) h (G ω x) := by
  obtain ⟨G, hGm, hG⟩ := exists_measurable_sector_infima P hm hEm
  have hsel : ∀ᵐ ω ∂P, ∀ x,
      G ω x ∈ rays ω x ∧ EndsIcc (FL ω x) (FU ω x) (G ω x) ∧
      (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
      (∀ g ∈ 𝒰 ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
      ∀ h ∈ rays ω x, EndsIcc (FL ω x) (FU ω x) h →
        (∀ g ∈ 𝒰 ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
        h = G ω x ∨ EndsCCW (FE ω x) h (G ω x) := by
    filter_upwards [hG, ae_isMetricConfig P hP, hrefs, hext, hsub, hnonempty]
      with ω hGω hω hrefsω hextω hsubω hnonemptyω
    intro x
    obtain ⟨ha, hasec, happ, hmin, hmax⟩ := hGω x hω (FL ω x) (FU ω x)
      (hrefsω x).1 (hrefsω x).2.1 (hrefsω x).2.2 (hextω x)
      (fun g hgU hg => by simpa only [hg.1] using (hsubω g hgU).2) (hnonemptyω x)
    exact ⟨ha, hasec, happ,
      fun g hgU hg0 => hmin g hgU (hg0 ▸ (hsubω g hgU).1),
      fun h hh hhs hlower => hmax h hh hhs (fun g hgU hg => hlower g hgU hg.1)⟩
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧
      (∀ x, FL ω x ∈ rays ω x ∧ FU ω x ∈ rays ω x ∧ FE ω x ∈ rays ω x) ∧
      (∀ x, EndsCCW (FU ω x) (FE ω x) (FL ω x)) ∧
      ∀ x, G ω x ∈ rays ω x ∧ EndsIcc (FL ω x) (FU ω x) (G ω x) ∧
        (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
        ∀ g ∈ 𝒰 ω, g ∈ rays ω x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g := by
    filter_upwards [ae_isMetricConfig P hP, hrefs, hext, hsel] with ω hω hr he hs
    exact ⟨hω, hr, he, fun x => ⟨(hs x).1, (hs x).2.1, (hs x).2.2.1,
      fun g hgU hg => (hs x).2.2.2.1 g hgU hg.1⟩⟩
  have htranslated : ∀ᵐ ω ∂P, ∀ z, IsMetricConfig (latticeShift z ω) ∧
      (∀ x, FL (latticeShift z ω) x ∈ rays (latticeShift z ω) x ∧
        FU (latticeShift z ω) x ∈ rays (latticeShift z ω) x ∧
        FE (latticeShift z ω) x ∈ rays (latticeShift z ω) x) ∧
      (∀ x, EndsCCW (FU (latticeShift z ω) x) (FE (latticeShift z ω) x)
        (FL (latticeShift z ω) x)) ∧
      ∀ x, G (latticeShift z ω) x ∈ rays (latticeShift z ω) x ∧
        EndsIcc (FL (latticeShift z ω) x) (FU (latticeShift z ω) x)
          (G (latticeShift z ω) x) ∧
        (∀ m, ∃ g ∈ 𝒰 (latticeShift z ω), g ∈ rays (latticeShift z ω) x ∧
          AgreeUpTo g (G (latticeShift z ω) x) m) ∧
        ∀ g ∈ 𝒰 (latticeShift z ω), g ∈ rays (latticeShift z ω) x →
          G (latticeShift z ω) x = g ∨ EndsCCW (FE (latticeShift z ω) x)
            (G (latticeShift z ω) x) g :=
    ae_all_iff.mpr fun z => (hP.1.1 z).quasiMeasurePreserving.ae hgood
  refine ⟨G, hGm, ?_, hsel⟩
  filter_upwards [hgood, htranslated, hcov, hEc] with ω hg ht hc hEω
  intro x z
  have hEz : (fun n => FE (latticeShift z ω) x n + z) = FE ω (x + z) := by
    funext n
    rw [hEω x z]
    exact sub_add_cancel _ _
  have haE : G (latticeShift z ω) x ≠ FE (latticeShift z ω) x := fun he =>
    not_endsIcc_exterior (ht z).1 ((ht z).2.1 x).1 ((ht z).2.1 x).2.1
      ((ht z).2.1 x).2.2 ((ht z).2.2.1 x) (he ▸ ((ht z).2.2.2 x).2.1)
  have hbE : G ω (x + z) ≠ fun n => FE (latticeShift z ω) x n + z := by
    rw [hEz]
    intro he
    exact not_endsIcc_exterior hg.1 (hg.2.1 (x + z)).1 (hg.2.1 (x + z)).2.1
      (hg.2.1 (x + z)).2.2 (hg.2.2.1 (x + z)) (he ▸ (hg.2.2.2 (x + z)).2.1)
  have heq := rooted_infima_add_eq hg.1 (ht z).1 (hc z)
    ((ht z).2.1 x).2.2 ((ht z).2.2.2 x).1 (hg.2.2.2 (x + z)).1 haE hbE
    ((ht z).2.2.2 x).2.2.1 (hg.2.2.2 (x + z)).2.2.1
    ((ht z).2.2.2 x).2.2.2
    (by simpa only [hEz] using (hg.2.2.2 (x + z)).2.2.2)
  exact funext fun n => eq_sub_iff_add_eq.mpr (congrFun heq n)

end AhlbergHoffman.A2.PartB.Ideal
