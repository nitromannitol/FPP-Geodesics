/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.TildeRAux
public import AhlbergHoffman.Bigeo.Core.Coupling

/-!
# Opposite coalescence: the pathwise step and the transfer assembly

The proof of `ae_opposite_coalescence`. `opp_coalesce_pathwise` is the deterministic step (exceptional labels
of `U` pass to `V_{n_k}`, lower rays of `U` have tails that are `W_{n_k}`-rays); `ae_opp_coalesce_of_inputs` is
the transfer and Fubini assembly, with the statements of `ae_prod_coalesce_of_exceptional`, `map_cut_coupling`,
`cut_transfer_upper` and `cut_transfer_lower` as hypotheses.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman AhlbergHoffman.Bigeo

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The conclusion of P1-41 for the exceptional labels of one chart. -/
def OppCoal (J : Chart μ D₀) (ω : Config) : Prop :=
  ∀ ρ ∈ exceptional J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
    BusemannLinearTo ω g (-ρ) → BusemannLinearTo ω h (-ρ) → R418.Coalesce g h

/-- The pathwise step. -/
theorem opp_coalesce_pathwise (J : Chart μ D₀) (U : Config) (hpos : ∀ e : Edge, 0 < U e)
    (V W : ℕ → Config) (nk : ℕ → ℕ) (hnk : StrictMono nk)
    (hco : ∀ n, ∀ ρ ∈ exceptional J (V n), ∀ x y : ℤ × ℤ, ∀ g ∈ rays (W n) x,
      ∀ h ∈ rays (W n) y, BusemannLinearTo (W n) g (-ρ) → BusemannLinearTo (W n) h (-ρ) →
        R418.Coalesce g h)
    (hup : ∀ (x : ℤ × ℤ), ∀ g ∈ rays U x, IsUpperRay J U g → ∀ K : Finset (ℤ × ℤ),
        ∀ᶠ k in atTop, IsRay (V (nk k)) g ∧
          (∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo U g ρ → BusemannLinearTo (V (nk k)) g ρ) ∧
          ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann U g B → IsBusemann (V (nk k)) g B' →
            ∀ a ∈ K, ∀ b ∈ K, B' a b = B a b)
    (hlow : ∀ n : ℕ, 1 ≤ n → ∀ (x : ℤ × ℤ), ∀ q ∈ rays U x, IsLowerRay J U q →
      ∃ L : ℕ, IsRay (W n) (fun j => q (L + j)) ∧
        ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo U q ρ →
          BusemannLinearTo (W n) (fun j => q (L + j)) ρ) :
    OppCoal J U := by
  intro ρ hρ x y g hg h hh hBg hBh
  have hρJ : ρ ∈ J.arc := hρ.1
  have hlowg : IsLowerRay J U g := ⟨injective_of_isRay_of_pos hpos hg.2, hg.2, ρ, hρJ, hBg⟩
  have hlowh : IsLowerRay J U h := ⟨injective_of_isRay_of_pos hpos hh.2, hh.2, ρ, hρJ, hBh⟩
  -- the exceptionality of `ρ` transfers to `V (nk k)` for all large `k`
  have hex : ∀ᶠ k in atTop, ρ ∈ exceptional J (V (nk k)) := by
    rcases hρ.2 with ⟨z, a, ha, b, hb, hab, hBa, hBb⟩ | ⟨z, w, a, ha, b, hb, hBa, hBb, Ba, Bb, hIa, hIb, hne⟩
    · have hua : IsUpperRay J U a := ⟨injective_of_isRay_of_pos hpos ha.2, ha.2, ρ, hρJ, hBa⟩
      have hub : IsUpperRay J U b := ⟨injective_of_isRay_of_pos hpos hb.2, hb.2, ρ, hρJ, hBb⟩
      filter_upwards [hup z a ha hua ∅, hup z b hb hub ∅] with k h1 h2
      exact ⟨hρJ, Or.inl ⟨z, a, ⟨ha.1, h1.1⟩, b, ⟨hb.1, h2.1⟩, hab, h1.2.1 ρ hBa, h2.2.1 ρ hBb⟩⟩
    · obtain ⟨c, d, hcd⟩ : ∃ c d, Ba c d ≠ Bb c d := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        exact hne (funext fun c => funext fun d => hcon c d)
      have hua : IsUpperRay J U a := ⟨injective_of_isRay_of_pos hpos ha.2, ha.2, ρ, hρJ, hBa⟩
      have hub : IsUpperRay J U b := ⟨injective_of_isRay_of_pos hpos hb.2, hb.2, ρ, hρJ, hBb⟩
      filter_upwards [hup z a ha hua {c, d}, hup w b hb hub {c, d}] with k h1 h2
      obtain ⟨Ba', hIa', -⟩ := h1.2.1 ρ hBa
      obtain ⟨Bb', hIb', -⟩ := h2.2.1 ρ hBb
      refine ⟨hρJ, Or.inr ⟨z, w, a, ⟨ha.1, h1.1⟩, b, ⟨hb.1, h2.1⟩, h1.2.1 ρ hBa, h2.2.1 ρ hBb,
        Ba', Bb', hIa', hIb', fun heq => hcd ?_⟩⟩
      have e1 := h1.2.2 Ba Ba' hIa hIa' c (by simp) d (by simp)
      have e2 := h2.2.2 Bb Bb' hIb hIb' c (by simp) d (by simp)
      have := congrFun (congrFun heq c) d
      rw [e1, e2] at this
      exact this
  obtain ⟨k, hk⟩ := (hex.and (eventually_ge_atTop 1)).exists
  have hn : 1 ≤ nk k := le_trans hk.2 (hnk.id_le k)
  obtain ⟨L, hL1, hL2⟩ := hlow (nk k) hn x g hg hlowg
  obtain ⟨M, hM1, hM2⟩ := hlow (nk k) hn y h hh hlowh
  obtain ⟨a, b, hab⟩ := hco (nk k) ρ hk.1 (g L) (h M) (fun j => g (L + j)) ⟨by simp, hL1⟩
    (fun j => h (M + j)) ⟨by simp, hM1⟩ (hL2 _ hBg) (hM2 _ hBh)
  exact ⟨L + a, M + b, fun n => by simpa [add_assoc] using hab n⟩

/-- Transfer and Fubini assembly: with the inputs P1-37–P1-40 (as hypotheses), `OppCoal J` holds a.s. -/
theorem ae_opp_coalesce_of_inputs (P : Measure Config) [IsProbabilityMeasure P] (J : Chart μ D₀)
    (hpos : ∀ᵐ ω ∂P, ∀ e : Edge, 0 < ω e)
    (h37 : ∀ᵐ vw ∂(P.prod P), ∀ ρ ∈ exceptional J vw.1, ∀ x y : ℤ × ℤ, ∀ g ∈ rays vw.2 x,
      ∀ h ∈ rays vw.2 y, BusemannLinearTo vw.2 g (-ρ) → BusemannLinearTo vw.2 h (-ρ) →
        R418.Coalesce g h)
    (h38 : ∀ n : ℕ, (P.prod (auxLaw P)).map
      (fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2)) = P.prod P)
    (h39 : ∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ᵐ p ∂(P.prod (auxLaw P)),
      ∀ (x : ℤ × ℤ), ∀ g ∈ rays p.1 x, IsUpperRay J p.1 g → ∀ K : Finset (ℤ × ℤ),
        ∀ᶠ k in atTop, IsRay (cutV J (nk k) p.1 p.2) g ∧
          (∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo p.1 g ρ →
            BusemannLinearTo (cutV J (nk k) p.1 p.2) g ρ) ∧
          ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann p.1 g B → IsBusemann (cutV J (nk k) p.1 p.2) g B' →
            ∀ a ∈ K, ∀ b ∈ K, B' a b = B a b)
    (h40 : ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ n : ℕ, 1 ≤ n → ∀ (x : ℤ × ℤ), ∀ q ∈ rays p.1 x,
      IsLowerRay J p.1 q → ∃ L : ℕ, IsRay (cutW J n p.1 p.2) (fun j => q (L + j)) ∧
        ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo p.1 q ρ →
          BusemannLinearTo (cutW J n p.1 p.2) (fun j => q (L + j)) ρ) :
    ∀ᵐ ω ∂P, OppCoal J ω := by
  obtain ⟨nk, hnk, h39⟩ := h39
  have hA : ∀ n : ℕ, ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ ρ ∈ exceptional J (cutV J n p.1 p.2),
      ∀ x y : ℤ × ℤ, ∀ g ∈ rays (cutW J n p.1 p.2) x, ∀ h ∈ rays (cutW J n p.1 p.2) y,
        BusemannLinearTo (cutW J n p.1 p.2) g (-ρ) → BusemannLinearTo (cutW J n p.1 p.2) h (-ρ) →
          R418.Coalesce g h := by
    intro n
    have hm : AEMeasurable (fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2))
        (P.prod (auxLaw P)) :=
      ((measurable_cutV J n).prodMk (measurable_cutW J n)).aemeasurable
    rw [← h38 n] at h37
    exact ae_of_ae_map hm h37
  have hB := ae_all_iff.2 hA
  have hpos' : ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ e : Edge, 0 < p.1 e :=
    Measure.quasiMeasurePreserving_fst.ae hpos
  have hall : ∀ᵐ p ∂(P.prod (auxLaw P)), OppCoal J p.1 := by
    filter_upwards [hB, hpos', h39, h40] with p h1 h2 h3 h4
    exact opp_coalesce_pathwise J p.1 h2 (fun n => cutV J n p.1 p.2) (fun n => cutW J n p.1 p.2)
      nk hnk h1 (fun x g hg hu K => h3 x g hg hu K) (fun n hn x q hq hl => h4 n hn x q hq hl)
  have h5 := Measure.ae_ae_of_ae_prod hall
  filter_upwards [h5] with ω hω
  exact hω.exists.choose_spec

end AhlbergHoffman.Bigeo.Part1
