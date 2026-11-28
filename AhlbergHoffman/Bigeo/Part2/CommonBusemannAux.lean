/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux5

/-!
# Helpers: common Busemann functions from the absence of forks

The almost sure conclusions about the absence of forks, opposite coalescence and the confinement enter at a
fixed configuration; the invariance of the Busemann functions under re-indexing enters as the hypothesis
`H22`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- Re-indexing of a bi-infinite path. -/
abbrev shiftPath (g : ℤ → ℤ × ℤ) (m : ℤ) : ℤ → ℤ × ℤ := fun n => g (n + m)

/-- The conclusion of P1-22 (re-indexing part) at one configuration. -/
def H22 (ω : Config) : Prop :=
  ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g → ∀ (m : ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
    (IsBusemann ω (upperArm fun n => g (n + m)) B ↔ IsBusemann ω (upperArm g) B) ∧
      (IsBusemann ω (lowerArm fun n => g (n + m)) B ↔ IsBusemann ω (lowerArm g) B)

theorem shiftPath_injective {g : ℤ → ℤ × ℤ} (hg : Function.Injective g) (m : ℤ) :
    Function.Injective (shiftPath g m) := fun a b h => by
  have := hg h; omega

theorem shiftPath_bigeodesic {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (m : ℤ) :
    IsBigeodesic ω (shiftPath g m) := fun i => by
  have e : (fun k : ℕ => shiftPath g m (i + k)) = fun k : ℕ => g (i + m + k) :=
    funext fun k => by simp only [shiftPath]; congr 1; ring
  rw [e]; exact hg (i + m)

theorem blt_upper_shift {ω : Config} (h : H22 ω) {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (m : ℤ)
    (ρ : Plane →L[ℝ] ℝ) :
    BusemannLinearTo ω (upperArm (shiftPath g m)) ρ ↔ BusemannLinearTo ω (upperArm g) ρ :=
  ⟨fun ⟨B, hB, ht⟩ => ⟨B, ((h g hg m B).1).1 hB, ht⟩, fun ⟨B, hB, ht⟩ => ⟨B, ((h g hg m B).1).2 hB, ht⟩⟩

theorem blt_lower_shift {ω : Config} (h : H22 ω) {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (m : ℤ)
    (ρ : Plane →L[ℝ] ℝ) :
    BusemannLinearTo ω (lowerArm (shiftPath g m)) ρ ↔ BusemannLinearTo ω (lowerArm g) ρ :=
  ⟨fun ⟨B, hB, ht⟩ => ⟨B, ((h g hg m B).2).1 hB, ht⟩, fun ⟨B, hB, ht⟩ => ⟨B, ((h g hg m B).2).2 hB, ht⟩⟩

theorem isBusemann_unique {ω : Config} {g : ℕ → ℤ × ℤ} {B B' : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) (h' : IsBusemann ω g B') : B = B' :=
  funext fun x => funext fun y => tendsto_nhds_unique (h x y) (h' x y)

theorem least_disagree {α : Type*} (f g : ℕ → α) (h : ∃ n, f n ≠ g n) :
    ∃ m : ℕ, f m ≠ g m ∧ ∀ n : ℕ, n < m → f n = g n := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun n hn => ?_⟩
  by_contra hne
  exact Nat.find_min h hn hne

/-- The conclusion of P1-41 at one configuration. -/
def OppCoalProp (J : Chart μ D₀) (ω : Config) : Prop :=
  (∀ ρ ∈ exceptional J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
        BusemannLinearTo ω g (-ρ) → BusemannLinearTo ω h (-ρ) → R418.Coalesce g h) ∧
      ∀ l ∈ exceptionalNeg J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
        BusemannLinearTo ω g (-l) → BusemannLinearTo ω h (-l) → R418.Coalesce g h

theorem upper_busemann_eq {J : Chart μ D₀} {ω : Config} (h22 : H22 ω) (hco : OppCoalProp J ω)
    (hlab : LabelProp μ ω) (hF : ∀ x, ¬ IsUpperFork J ω x)
    {p q : ℤ → ℤ × ℤ} (hpi : Function.Injective p) (hpb : IsBigeodesic ω p)
    (hqi : Function.Injective q) (hqb : IsBigeodesic ω q) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc)
    (hpρ : BusemannLinearTo ω (upperArm p) ρ) (hqρ : BusemannLinearTo ω (upperArm q) ρ)
    {B B' : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (upperArm p) B)
    (hB' : IsBusemann ω (upperArm q) B') : B = B' := by
  by_contra hne
  have hex : ρ ∈ exceptional J ω := ⟨hρ, Or.inr ⟨p 0, q 0, upperArm p, upperArm_mem_rays hpb,
    upperArm q, upperArm_mem_rays hqb, hpρ, hqρ, B, B', hB, hB', hne⟩⟩
  obtain ⟨ρ1, -, hu1, hl1⟩ := hlab p hpi hpb
  obtain ⟨ρ2, -, hu2, hl2⟩ := hlab q hqi hqb
  have e1 := eq_of_busemannLinearTo_same hu1 hpρ
  have e2 := eq_of_busemannLinearTo_same hu2 hqρ
  subst e1 e2
  obtain ⟨a, c, hac⟩ := hco.1 _ hex (p 0) (q 0) _ (lowerArm_mem_rays hpb) _ (lowerArm_mem_rays hqb) hl1 hl2
  set p1 := shiftPath p (-(a : ℤ)) with hp1
  set q1 := shiftPath q (-(c : ℤ)) with hq1
  have hag : ∀ n : ℤ, n ≤ 0 → p1 n = q1 n := by
    intro n hn
    obtain ⟨t, ht⟩ : ∃ t : ℕ, n = -(t : ℤ) := ⟨n.natAbs, by omega⟩
    have := hac t
    simp only [lowerArm_apply] at this
    simp only [hp1, hq1, shiftPath, ht]
    rw [show -(t : ℤ) + -(a : ℤ) = -((a + t : ℕ) : ℤ) by push_cast; ring,
      show -(t : ℤ) + -(c : ℤ) = -((c + t : ℕ) : ℤ) by push_cast; ring]
    exact this
  by_cases hall : ∀ n : ℕ, p1 n = q1 n
  · apply hne
    have h1 : IsBusemann ω (upperArm p1) B := ((h22 p hpb (-(a : ℤ)) B).1).2 hB
    have h2 : IsBusemann ω (upperArm q1) B' := ((h22 q hqb (-(c : ℤ)) B').1).2 hB'
    have : upperArm p1 = upperArm q1 := funext hall
    rw [this] at h1
    exact isBusemann_unique h1 h2
  · push Not at hall
    obtain ⟨m, hm, hmin⟩ := least_disagree (fun n : ℕ => p1 n) (fun n : ℕ => q1 n) hall
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this
      exact hm (hag 0 le_rfl)
    set p2 := shiftPath p1 ((m : ℤ) - 1) with hp2
    set q2 := shiftPath q1 ((m : ℤ) - 1) with hq2
    have hp1b : IsBigeodesic ω p1 := shiftPath_bigeodesic hpb _
    have hq1b : IsBigeodesic ω q1 := shiftPath_bigeodesic hqb _
    apply hF (p2 0)
    refine ⟨p2, q2, shiftPath_injective (shiftPath_injective hpi _) _, shiftPath_bigeodesic hp1b _,
      shiftPath_injective (shiftPath_injective hqi _) _, shiftPath_bigeodesic hq1b _,
      ⟨_, hρ, ?_, ?_⟩, ?_, rfl, ?_⟩
    · exact (blt_upper_shift h22 hp1b _ _).2 ((blt_upper_shift h22 hpb _ _).2 hpρ)
    · exact (blt_upper_shift h22 hq1b _ _).2 ((blt_upper_shift h22 hqb _ _).2 hqρ)
    · intro n hn
      simp only [hp2, hq2, shiftPath]
      rcases le_or_gt (n + ((m : ℤ) - 1)) 0 with h | h
      · exact hag _ h
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h.le
        rw [hk]
        exact hmin k (by omega)
    · simp only [hp2, hq2, shiftPath]
      rw [show (1 : ℤ) + ((m : ℤ) - 1) = (m : ℤ) by ring]
      exact hm

theorem lower_busemann_eq {J : Chart μ D₀} {ω : Config} (h22 : H22 ω) (hco : OppCoalProp J ω)
    (hlab : LabelProp μ ω) (hF : ∀ x, ¬ IsLowerFork J ω x)
    {p q : ℤ → ℤ × ℤ} (hpi : Function.Injective p) (hpb : IsBigeodesic ω p)
    (hqi : Function.Injective q) (hqb : IsBigeodesic ω q) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc)
    (hpρ : BusemannLinearTo ω (upperArm p) ρ) (hqρ : BusemannLinearTo ω (upperArm q) ρ)
    {B B' : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (lowerArm p) B)
    (hB' : IsBusemann ω (lowerArm q) B') : B = B' := by
  by_contra hne
  obtain ⟨ρ1, -, hu1, hl1⟩ := hlab p hpi hpb
  obtain ⟨ρ2, -, hu2, hl2⟩ := hlab q hqi hqb
  have e1 := eq_of_busemannLinearTo_same hu1 hpρ
  have e2 := eq_of_busemannLinearTo_same hu2 hqρ
  rw [e1] at hl1
  rw [e2] at hl2
  have hu1 := hpρ
  have hu2 := hqρ
  have hex : -ρ ∈ exceptionalNeg J ω := ⟨by simpa [Chart.negArc] using hρ,
    Or.inr ⟨p 0, q 0, lowerArm p, lowerArm_mem_rays hpb, lowerArm q, lowerArm_mem_rays hqb, hl1, hl2,
      B, B', hB, hB', hne⟩⟩
  obtain ⟨a, c, hac⟩ := hco.2 _ hex (p 0) (q 0) _ (upperArm_mem_rays hpb) _ (upperArm_mem_rays hqb)
    (by rw [neg_neg]; exact hu1) (by rw [neg_neg]; exact hu2)
  set p1 := shiftPath p (a : ℤ) with hp1
  set q1 := shiftPath q (c : ℤ) with hq1
  have hag : ∀ n : ℤ, 0 ≤ n → p1 n = q1 n := by
    intro n hn
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hn
    have := hac t
    simp only [upperArm_apply] at this
    simp only [hp1, hq1, shiftPath, ht]
    rw [show (t : ℤ) + (a : ℤ) = ((a + t : ℕ) : ℤ) by push_cast; ring,
      show (t : ℤ) + (c : ℤ) = ((c + t : ℕ) : ℤ) by push_cast; ring]
    exact this
  by_cases hall : ∀ n : ℕ, p1 (-(n : ℤ)) = q1 (-(n : ℤ))
  · apply hne
    have h1 : IsBusemann ω (lowerArm p1) B := ((h22 p hpb (a : ℤ) B).2).2 hB
    have h2 : IsBusemann ω (lowerArm q1) B' := ((h22 q hqb (c : ℤ) B').2).2 hB'
    have : lowerArm p1 = lowerArm q1 := funext hall
    rw [this] at h1
    exact isBusemann_unique h1 h2
  · push Not at hall
    obtain ⟨m, hm, hmin⟩ := least_disagree (fun n : ℕ => p1 (-(n : ℤ))) (fun n : ℕ => q1 (-(n : ℤ))) hall
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this
      exact hm (hag 0 le_rfl)
    set p2 := shiftPath p1 (-((m : ℤ) - 1)) with hp2
    set q2 := shiftPath q1 (-((m : ℤ) - 1)) with hq2
    have hp1b : IsBigeodesic ω p1 := shiftPath_bigeodesic hpb _
    have hq1b : IsBigeodesic ω q1 := shiftPath_bigeodesic hqb _
    apply hF (p2 0)
    refine ⟨p2, q2, shiftPath_injective (shiftPath_injective hpi _) _, shiftPath_bigeodesic hp1b _,
      shiftPath_injective (shiftPath_injective hqi _) _, shiftPath_bigeodesic hq1b _,
      ⟨_, hρ, ?_, ?_⟩, ?_, rfl, ?_⟩
    · exact (blt_lower_shift h22 hp1b _ _).2 ((blt_lower_shift h22 hpb _ _).2 hl1)
    · exact (blt_lower_shift h22 hq1b _ _).2 ((blt_lower_shift h22 hqb _ _).2 hl2)
    · intro n hn
      simp only [hp2, hq2, shiftPath]
      rcases le_or_gt 0 (n + -((m : ℤ) - 1)) with h | h
      · exact hag _ h
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(n + -((m : ℤ) - 1)))
        have := hmin k (by omega)
        have e : n + -((m : ℤ) - 1) = -(k : ℤ) := by omega
        rw [e]; exact this
    · simp only [hp2, hq2, shiftPath]
      rw [show -1 + -((m : ℤ) - 1) = -(m : ℤ) by ring]
      exact hm

end AhlbergHoffman.Bigeo.Part2
