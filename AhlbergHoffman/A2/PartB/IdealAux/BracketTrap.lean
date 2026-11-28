/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrapLower
public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrapUpper

/-!
# Confined late witnesses bracket point-to-family limits

The environment is pathwise, and compatibility is stated explicitly. A single radius
works for every pair of witnesses. Confinement is used to keep each witness disjoint
from the exterior reference. No geodesicity is asserted for a reference prefix
concatenated with a witness.
-/

@[expose] public section

open Set Filter SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem bracket_family_disjoint_or_coalesce {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hcompat : ∀ x i n, G (G x i) n = G x (i + n))
    {a : ℕ → ℤ × ℤ} (ha : ∃ w, a = G w) (y : ℤ × ℤ) :
    Coalesce (G y) a ∨ Disjoint (range (G y)) (range a) := by
  by_cases hc : Coalesce (G y) a
  · exact Or.inl hc
  right
  obtain ⟨w, rfl⟩ := ha
  refine disjoint_left.mpr ?_
  rintro z ⟨i, rfl⟩ ⟨j, hj⟩
  exact hc (bracket_coalesce_of_meet hcompat hj.symm)

theorem bracket_family_suffix {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hcompat : ∀ x i n, G (G x i) n = G x (i + n))
    {a : ℕ → ℤ × ℤ} (ha : ∃ w, a = G w) (s : ℕ) :
    ∃ w, (fun n => a (s + n)) = G w := by
  obtain ⟨w, hw⟩ := ha
  refine ⟨a s, funext fun n => ?_⟩
  rw [hw]
  exact (hcompat w s n).symm

theorem bracket_endsIcc_coalesce {L U a b : ℕ → ℤ × ℤ}
    (hc : Coalesce a b) (hs : EndsIcc L U a) : EndsIcc L U b :=
  endsIcc_congr_coalesce ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩ hc hs

/-- Proved pathwise bracketing, with the geometric confinement retained from
the late-witness construction and compatibility of the environmental family. -/
theorem planar_bracket_of_env {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i n, G (G x i) n = G x (i + n))
    (x y : ℤ × ℤ) (hnL : ¬ Coalesce (G y) (FL x)) (hnU : ¬ Coalesce (G y) (FU x)) :
    ∃ R : ℕ, ∀ a b : ℕ → ℤ × ℤ, (∃ w, a = G w) → (∃ w, b = G w) →
      (∃ i, a 0 = FL x i) → (∃ i, b 0 = FU x i) →
      EndsIcc (FL x) (FU x) a → EndsIcc (FL x) (FU x) b →
      (∀ n, Late.InSector (FL x) (FU x) (a n)) →
      (∀ n, Late.InSector (FL x) (FU x) (b n)) →
      (∀ n, (R : ℤ) < max |(a n).1| |(a n).2|) →
      (∀ n, (R : ℤ) < max |(b n).1| |(b n).2|) →
      ∀ k, IsGeodesicPrefixLimit ω x (G y) k →
        (Coalesce a k ∨ EndsCCW (FE x) a k) ∧
          (Coalesce k b ∨ EndsCCW (FE x) k b) := by
  have hω := env.metric
  obtain ⟨hL, hU, hE⟩ := env.refs x
  have hr := (env.hG y).1
  have hrsec : EndsIcc (FL x) (FU x) (G y) :=
    endsIcc_congr_coalesce (env.Lc y x) (env.Uc y x) ⟨0, 0, fun _ => rfl⟩ (env.hG y).2.1
  have hrbetween : EndsCCW (FL x) (G y) (FU x) := by
    rcases hrsec with hc | hc | ho
    · exact (hnL hc).elim
    · exact (hnU hc).elim
    · exact ho
  obtain ⟨p⟩ : Nonempty (grid.Walk x y) :=
    Glue.grid_eq_squareLattice ▸ squareLattice_connected.preconnected x y
  have hnLE : ¬ Coalesce (FL x) (FE x) :=
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hL.2)
      (Glue.isRay_planar hω.1 hE.2) (env.ext x).rotate.rotate
  have hnUE : ¬ Coalesce (FU x) (FE x) := fun hc =>
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hE.2)
      (Glue.isRay_planar hω.1 hU.2) (env.ext x).rotate (PartA.coalesce_symmetric hc)
  obtain ⟨RL, hLp, hLaE, hLtail⟩ := exists_bracket_trap_radius hω hL hU hE (env.ext x)
    hL hr hnLE (fun hc => hnL (PartA.coalesce_symmetric hc)) p
  obtain ⟨RU, hUp, hUbE, hUtail⟩ := exists_bracket_trap_radius hω hL hU hE (env.ext x)
    hU hr hnUE (fun hc => hnU (PartA.coalesce_symmetric hc)) p
  refine ⟨max RL RU, ?_⟩
  intro a b hag hbg ha0 hb0 hasec hbsec haconf hbconf haR hbR k hk
  have hksec : EndsIcc (FL x) (FU x) k := by
    rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω hL hU hr hrbetween hk with
      hc | hc | ho
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr ho)
  have haRL : ∀ n, (RL : ℤ) < max |(a n).1| |(a n).2| := by
    intro n
    exact lt_of_le_of_lt (by exact_mod_cast le_max_left RL RU) (haR n)
  have hbRU : ∀ n, (RU : ℤ) < max |(b n).1| |(b n).2| := by
    intro n
    exact lt_of_le_of_lt (by exact_mod_cast le_max_right RL RU) (hbR n)
  constructor
  · by_cases hcaL : Coalesce a (FL x)
    · by_cases hckL : Coalesce k (FL x)
      · exact Or.inl (PartA.coalesce_trans hcaL (PartA.coalesce_symmetric hckL))
      · exact Or.inr (bracket_ends_congr_second (PartA.coalesce_symmetric hcaL)
          (bracket_cut_above_lower (env.ext x) hksec hckL))
    obtain ⟨i, hi⟩ := ha0
    have ha : a ∈ rays ω (FL x i) := by
      obtain ⟨w, hw⟩ := hag
      have har : a ∈ rays ω (a 0) := by rw [hw]; exact bracket_root_self (env.hG w).1
      rwa [hi] at har
    obtain ⟨j, s, -, has, hsplit⟩ := bracket_fork hL ha hcaL
    let a' := fun n => a (s + n)
    have hca : Coalesce a a' := bracket_coalesce_suffix a s
    have ha'R : ∀ n, (RL : ℤ) < max |(a' n).1| |(a' n).2| := fun n => haRL (s + n)
    have hjR : (RL : ℤ) < max |(FL x j).1| |(FL x j).2| := by
      have hroot : a' 0 = FL x j := has.1
      rw [← hroot]
      exact ha'R 0
    obtain ⟨hdE, hdr, hdp⟩ := hLtail j hjR
    have ha'E := hLaE a' (fun n => haconf (s + n)) ha'R
    have hp' : ∀ z ∈ p.support, z ∉ range (fun n => FL x (j + n)) ∪ range a' := by
      intro z hz hm
      rcases hm with hm | ⟨n, hn⟩
      · exact hdp z hz hm
      · have hlo := hLp z hz
        have hhi := ha'R n
        rw [hn] at hhi
        omega
    have hna'L : ¬ Coalesce a' (FL x) := fun hc => hcaL (PartA.coalesce_trans hca hc)
    have hbound := bracket_lower_at_fork env has (bracket_endsIcc_coalesce hca hasec)
      hna'L hrbetween hsplit hdE ha'E hdr
      (bracket_family_disjoint_or_coalesce hcompat (bracket_family_suffix hcompat hag s) y)
      p hp' hk hksec
    exact hbound.imp (PartA.coalesce_trans hca)
      (bracket_ends_congr_second (PartA.coalesce_symmetric hca))
  · by_cases hcbU : Coalesce b (FU x)
    · by_cases hckU : Coalesce k (FU x)
      · exact Or.inl (PartA.coalesce_trans hckU (PartA.coalesce_symmetric hcbU))
      · exact Or.inr (bracket_ends_congr_third (PartA.coalesce_symmetric hcbU)
          (bracket_cut_below_upper (env.ext x) hksec hckU))
    obtain ⟨i, hi⟩ := hb0
    have hb : b ∈ rays ω (FU x i) := by
      obtain ⟨w, hw⟩ := hbg
      have hbr : b ∈ rays ω (b 0) := by rw [hw]; exact bracket_root_self (env.hG w).1
      rwa [hi] at hbr
    obtain ⟨j, s, -, hbs, hsplit⟩ := bracket_fork hU hb hcbU
    let b' := fun n => b (s + n)
    have hcb : Coalesce b b' := bracket_coalesce_suffix b s
    have hb'R : ∀ n, (RU : ℤ) < max |(b' n).1| |(b' n).2| := fun n => hbRU (s + n)
    have hjR : (RU : ℤ) < max |(FU x j).1| |(FU x j).2| := by
      have hroot : b' 0 = FU x j := hbs.1
      rw [← hroot]
      exact hb'R 0
    obtain ⟨hdE, hdr, hdp⟩ := hUtail j hjR
    have hb'E := hUbE b' (fun n => hbconf (s + n)) hb'R
    have hp' : ∀ z ∈ p.support, z ∉ range (fun n => FU x (j + n)) ∪ range b' := by
      intro z hz hm
      rcases hm with hm | ⟨n, hn⟩
      · exact hdp z hz hm
      · have hlo := hUp z hz
        have hhi := hb'R n
        rw [hn] at hhi
        omega
    have hnb'U : ¬ Coalesce b' (FU x) := fun hc => hcbU (PartA.coalesce_trans hcb hc)
    have hbound := bracket_upper_at_fork env hbs (bracket_endsIcc_coalesce hcb hbsec)
      hnb'U hrbetween hsplit hdE hb'E hdr
      (bracket_family_disjoint_or_coalesce hcompat (bracket_family_suffix hcompat hbg s) y)
      p hp' hk hksec
    exact hbound.imp (fun hc => PartA.coalesce_trans hc (PartA.coalesce_symmetric hcb))
      (bracket_ends_congr_third (PartA.coalesce_symmetric hcb))

end AhlbergHoffman.A2.PartB.Ideal
