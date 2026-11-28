/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExtremalContactLimits

/-!
# The list of exceptional coefficients (8.5): the pathwise containment

Source: Part I, Section 8.

The deterministic part of the argument, for one fixed sample `ω`, given the conclusions of the preceding lemmas
at `ω`:

* `exists_sep_pair`: two ordinary limits at the contact of one supporting form that differ somewhere differ at a
  separated pair `(a, c)` on one row (a common far site `c` and the additivity of the limits, which is the width
  triangle inequality of the paper);
* `limsup_le_liminf_of_lt`: the order of the extremal limits at two separated contacts, from the order of ordinary
  limits;
* `exists_entry_eq`: for `l_ac(r) < v < u_ac(r)` the coefficients `s` of `D` with `u_ac(s) < v` are exactly those
  below `r`, so the recorded supremum is `r`.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.ExceptionalCoefficientListAux

/-- The offset bound at the site `a` for late terminals `z → U`: every simple geodesic from `a` to `z` stays within
distance `H` of `a` on or below the row of `a`. -/
def OffsetBound (ω : Config) (U : Set Plane) (a : ℤ × ℤ) (H : ℕ) : Prop :=
  ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
    ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ H

/-- The contact arc of a supporting form is compact, nonempty and consists of unit vectors. -/
theorem arc_facts {μ : PlaneNorm} {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f) :
    IsCompact (contactArc μ f) ∧ (contactArc μ f).Nonempty ∧ ∀ u ∈ contactArc μ f, ‖u‖ = 1 :=
  ⟨Convex.isCompact_contactArc (μ := μ.1) f, Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf,
    fun _ hu => hu.1⟩

/-- At any contact arc of a supporting form, `liminf ≤ limsup` of the differences (via an ordinary limit attaining
the limsup). -/
theorem liminf_le_limsup_arc (ω : Config) {μ : PlaneNorm} {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f)
    (a b : ℤ × ℤ) :
    Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact (contactArc μ f)) ≤
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z)
        (toContact (contactArc μ f)) := by
  obtain ⟨hK, hne, hK1⟩ := arc_facts hf
  obtain ⟨⟨P, hP, hPv⟩, -, h3⟩ := exists_isContactLimit_eq_limsup_and_liminf ω _ hK hne hK1 a b
  rw [← hPv]
  exact (h3 P hP).1

/-- If every ordinary limit at the contact of `fs` is at most every ordinary limit at the contact of `ft` at the pair
`(a, b)`, then the limsup of the differences along `z → ` the contact of `fs` is at most the liminf along `z → ` the
contact of `ft`. -/
theorem limsup_le_liminf_of_ord (ω : Config) {μ : PlaneNorm} {fs ft : Plane →L[ℝ] ℝ} (hs : IsSupporting μ fs)
    (ht : IsSupporting μ ft) (a b : ℤ × ℤ)
    (hord : ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fs) Ps →
      IsContactLimit ω (contactArc μ ft) Pt → Ps a b ≤ Pt a b) :
    Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z)
        (toContact (contactArc μ fs)) ≤
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z)
        (toContact (contactArc μ ft)) := by
  obtain ⟨hKs, hnes, hK1s⟩ := arc_facts hs
  obtain ⟨hKt, hnet, hK1t⟩ := arc_facts ht
  obtain ⟨⟨Ps, hPs, hPsv⟩, -, -⟩ := exists_isContactLimit_eq_limsup_and_liminf ω _ hKs hnes hK1s a b
  obtain ⟨-, ⟨Pt, hPt, hPtv⟩, -⟩ := exists_isContactLimit_eq_limsup_and_liminf ω _ hKt hnet hK1t a b
  rw [← hPsv, ← hPtv]
  exact hord Ps Pt hPs hPt

/-- Two ordinary limits at one contact that differ at a pair on one row differ at a separated pair `(a, c)` on one
row: `c` is a common far site and `P a b - Q a b = (P - Q)(a, c) - (P - Q)(b, c)` by additivity. -/
theorem exists_sep_pair {ω : Config} {U K : Set Plane} {P Q : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hP : IsContactLimit ω K P) (hQ : IsContactLimit ω K Q)
    (hpers : ∀ᶠ n : ℤ in atTop, ∃ a b : ℤ × ℤ, a.2 = n ∧ b.2 = n ∧ P a b ≠ Q a b)
    (hfar : ∀ a b : ℤ × ℤ, a.2 = b.2 → ∃ c : ℤ × ℤ, c.2 = a.2 ∧ a.1 < c.1 ∧ b.1 < c.1 ∧
      ∃ Ha Hb Hc : ℕ, 2 * (Ha : ℤ) < c.1 - a.1 ∧ 2 * (Hc : ℤ) < c.1 - a.1 ∧
        2 * (Hb : ℤ) < c.1 - b.1 ∧ 2 * (Hc : ℤ) < c.1 - b.1 ∧
        OffsetBound ω U a Ha ∧ OffsetBound ω U b Hb ∧ OffsetBound ω U c Hc) :
    ∃ a c : ℤ × ℤ, a.2 = c.2 ∧ ∃ Ha Hc : ℕ, a.1 + Ha + Hc < c.1 ∧
      OffsetBound ω U a Ha ∧ OffsetBound ω U c Hc ∧ P a c ≠ Q a c := by
  obtain ⟨n, a, b, ha, hb, hab⟩ := hpers.exists
  obtain ⟨c, hc, hac, hbc, Ha, Hb, Hc, h1, h2, h3, h4, hA, hB, hC⟩ := hfar a b (ha.trans hb.symm)
  have e1 : P a b + P b c = P a c := hP.add a b c
  have e2 : Q a b + Q b c = Q a c := hQ.add a b c
  by_cases h : P a c = Q a c
  · refine ⟨b, c, by omega, Hb, Hc, by omega, hB, hC, ?_⟩
    intro hbc'
    apply hab
    linarith
  · exact ⟨a, c, by omega, Ha, Hc, by omega, hA, hC, h⟩

/-- A supremum over `D` of terms that are at most `r` and at least `s` at each `s < r` in `D`, where `D` accumulates
at `r` from below, equals `r`. -/
theorem iSup_mem_eq {D : Set ℝ} {r : ℝ} (g : ℝ → EReal)
    (hacc : ∀ η : ℝ, 0 < η → ∃ s ∈ D, r - η < s ∧ s < r)
    (hle : ∀ s ∈ D, g s ≤ (r : EReal)) (hge : ∀ s ∈ D, s < r → ((s : ℝ) : EReal) ≤ g s) :
    (⨆ s ∈ D, g s) = (r : EReal) := by
  refine le_antisymm (iSup₂_le hle) ?_
  refine le_of_forall_lt fun c hc => ?_
  induction c using EReal.rec with
  | bot =>
    obtain ⟨s, hs, -, hsr⟩ := hacc 1 one_pos
    exact lt_of_lt_of_le (EReal.bot_lt_coe s) ((hge s hs hsr).trans (le_iSup₂ (f := fun s _ => g s) s hs))
  | top => exact absurd hc (not_lt_of_ge le_top)
  | coe c =>
    have hcr : c < r := by exact_mod_cast hc
    obtain ⟨s, hs, hcs, hsr⟩ := hacc (r - c) (by linarith)
    have hcs' : c < s := by linarith
    exact lt_of_lt_of_le (by exact_mod_cast hcs')
      ((hge s hs hsr).trans (le_iSup₂ (f := fun s _ => g s) s hs))

/-- **The recorded entry equals `r`** (8.5), for one sample. -/
theorem exists_entry_eq {ω : Config} {μ : PlaneNorm} {U : Set Plane}
    (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1)
    (hpers : ∀ f : Plane →L[ℝ] ℝ, IsSupporting μ f → (∀ u ∈ contactArc μ f, 0 < u 1) →
      ∀ Pl Ql : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ f) Pl →
        IsContactLimit ω (contactArc μ f) Ql → ∀ x y : ℤ × ℤ, Pl x y ≠ Ql x y →
          ∀ᶠ n : ℤ in atTop, ∃ a b : ℤ × ℤ, a.2 = n ∧ b.2 = n ∧ Pl a b ≠ Ql a b)
    (hfar : ∀ a b : ℤ × ℤ, a.2 = b.2 → ∃ c : ℤ × ℤ, c.2 = a.2 ∧ a.1 < c.1 ∧ b.1 < c.1 ∧
      ∃ Ha Hb Hc : ℕ, 2 * (Ha : ℤ) < c.1 - a.1 ∧ 2 * (Hc : ℤ) < c.1 - a.1 ∧
        2 * (Hb : ℤ) < c.1 - b.1 ∧ 2 * (Hc : ℤ) < c.1 - b.1 ∧
        OffsetBound ω U a Ha ∧ OffsetBound ω U b Hb ∧ OffsetBound ω U c Hc)
    (hord : ∀ fs ft : Plane →L[ℝ] ℝ, IsSupporting μ fs → IsSupporting μ ft →
      contactArc μ fs ⊆ U → contactArc μ ft ⊆ U →
      (∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ ft, u 0 * v 1 < v 0 * u 1) →
      ∀ (a b : ℤ × ℤ) (Ha Hb : ℕ), a.2 = b.2 → a.1 + Ha + Hb < b.1 →
        OffsetBound ω U a Ha → OffsetBound ω U b Hb →
        ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fs) Ps →
          IsContactLimit ω (contactArc μ ft) Pt → Ps a b ≤ Pt a b)
    {φ : ℝ → Plane →L[ℝ] ℝ} {I D : Set ℝ} (hDI : D ⊆ I)
    (hφ : ∀ s ∈ I, IsSupporting μ (φ s) ∧ contactArc μ (φ s) ⊆ U)
    (hφord : ∀ s ∈ I, ∀ t ∈ I, s < t →
      ∀ u ∈ contactArc μ (φ s), ∀ v ∈ contactArc μ (φ t), u 0 * v 1 < v 0 * u 1)
    {r : ℝ} (hr : r ∈ I) (hacc : ∀ η : ℝ, 0 < η → ∃ s ∈ D, r - η < s ∧ s < r)
    (hpos : ∃ x y : ℤ × ℤ,
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z)
          (toContact (contactArc μ (φ r))) ≠
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z)
          (toContact (contactArc μ (φ r)))) :
    ∃ a b : ℤ × ℤ, a.2 = b.2 ∧ a.1 < b.1 ∧ ∃ v : ℚ,
      (⨆ s ∈ D, if Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z)
          (toContact (contactArc μ (φ s))) < (v : ℝ) then (s : EReal) else ⊥) = (r : EReal) := by
  obtain ⟨x, y, hxy⟩ := hpos
  obtain ⟨hKc, hKne, hK1⟩ := arc_facts (hφ r hr).1
  obtain ⟨⟨P, hP, hPv⟩, ⟨Q, hQ, hQv⟩, -⟩ :=
    exists_isContactLimit_eq_limsup_and_liminf ω _ hKc hKne hK1 x y
  have hPQ : P x y ≠ Q x y := by rw [hPv, hQv]; exact hxy
  have hpos1 : ∀ u ∈ contactArc μ (φ r), 0 < u 1 := fun u hu => (hU1 u ((hφ r hr).2 hu)).2
  obtain ⟨a, c, hrow, Ha, Hc, hsep, hAa, hAc, hne⟩ :=
    exists_sep_pair hP hQ (hpers (φ r) (hφ r hr).1 hpos1 P Q hP hQ x y hPQ) hfar
  have hac : a.1 < c.1 := by
    have := Int.natCast_nonneg Ha
    have := Int.natCast_nonneg Hc
    omega
  -- positive width at the separated pair
  obtain ⟨-, -, h3⟩ := exists_isContactLimit_eq_limsup_and_liminf ω _ hKc hKne hK1 a c
  have hlt : Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω c z)
        (toContact (contactArc μ (φ r))) <
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω c z)
        (toContact (contactArc μ (φ r))) := by
    have h1 := h3 P hP
    have h2 := h3 Q hQ
    rcases lt_or_gt_of_ne hne with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn hlt
  -- the order of the extremal limits at separated contacts
  have key : ∀ s ∈ I, ∀ t ∈ I, s < t →
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω c z)
          (toContact (contactArc μ (φ s))) ≤
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω c z)
          (toContact (contactArc μ (φ t))) := fun s hs t ht hst =>
    limsup_le_liminf_of_ord ω (hφ s hs).1 (hφ t ht).1 a c
      (hord (φ s) (φ t) (hφ s hs).1 (hφ t ht).1 (hφ s hs).2 (hφ t ht).2 (hφord s hs t ht hst) a c Ha Hc
        hrow hsep hAa hAc)
  refine ⟨a, c, hrow, hac, v, ?_⟩
  refine iSup_mem_eq _ hacc (fun s hs => ?_) (fun s hs hsr => ?_)
  · split_ifs with hlim
    · have hsr : s < r := by
        by_contra hrs
        push Not at hrs
        rcases hrs.eq_or_lt with h | h
        · subst h
          linarith
        · have h1 := key r hr s (hDI hs) h
          have h2 := liminf_le_limsup_arc ω (hφ s (hDI hs)).1 a c
          linarith
      exact_mod_cast hsr.le
    · exact bot_le
  · have h1 := key s (hDI hs) r hr hsr
    split_ifs with hlim
    · exact le_rfl
    · exact absurd (by linarith) hlim

end AhlbergHoffman.Ordinary.ExceptionalCoefficientListAux
