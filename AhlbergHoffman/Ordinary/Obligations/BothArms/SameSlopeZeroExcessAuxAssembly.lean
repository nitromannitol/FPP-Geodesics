/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.SameSlopeZeroExcessAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LineExcessAndArmFields
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# Equal forward fields in two frames give zero excess

Deterministic assembly for (11.2): if the forward arm fields of two injective bigeodesics agree in `ω`, and the forward
arm fields of their point reflections agree in the reflected configuration `ω'`, then the two backward arm fields agree
in `ω`, and the limiting excess of one line through every vertex of the other vanishes.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.SameSlopeZeroExcessAux

/-- Equal forward arm fields in `ω` and in the reflected configuration `ω'` give zero limiting excess of `p` through
every vertex of `q`. -/
theorem tendsto_passExcess_zero_of_reflected {μ : PlaneNorm} {ω' ω : Config}
    (hT : ∀ x y : ℤ × ℤ, passageTime ω' x y = passageTime ω (-x) (-y))
    (hbig : ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω' g ↔ IsBigeodesic ω (fun i => -g i))
    (hF : ForwardFieldsEqual μ ω) (hF' : ForwardFieldsEqual μ ω') (hlin : InjectiveRaysLinear μ ω) :
    ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
      IsBigeodesic ω q → ∀ f : Plane →L[ℝ] ℝ, IsSupporting μ f → 0 < f (!₂[0, 1]) →
        BusemannLinearTo ω (fun j : ℕ => p j) f → BusemannLinearTo ω (fun j : ℕ => q j) f →
          ∀ y ∈ Set.range q,
            Tendsto (fun N : ℕ => passExcess ω y (p (-(N : ℤ))) (p N)) atTop (𝓝 0) := by
  intro p q hpinj hp hqinj hq f hf hf1 hpf hqf y hy
  obtain ⟨Bm, hBm, hBm', hlinp⟩ := exists_reflected_arm hT hlin hpinj hp hpf
  obtain ⟨Cm, hCm, hCm', hlinq⟩ := exists_reflected_arm hT hlin hqinj hq hqf
  obtain ⟨Bp, hBp, -⟩ := id hpf
  obtain ⟨Cp, hCp, -⟩ := id hqf
  have hBpCp : Bp = Cp := hF p q hpinj hp hqinj hq f hf hf1 hpf hqf Bp Cp hBp hCp
  have hreflect : ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      Function.Injective (fun i => -g (-i)) ∧ IsBigeodesic ω' (fun i => -g (-i)) := fun g hg hgb =>
    ⟨fun a b hab => by simpa using hg (neg_injective hab),
      (hbig _).2 (by simpa using R418.Sector.isBigeodesic_neg hgb)⟩
  obtain ⟨hpinj', hp'⟩ := hreflect p hpinj hp
  obtain ⟨hqinj', hq'⟩ := hreflect q hqinj hq
  have hBC : (fun x y => Bm (-x) (-y)) = fun x y => Cm (-x) (-y) :=
    hF' (fun i => -p (-i)) (fun i => -q (-i)) hpinj' hp' hqinj' hq' f hf hf1 hlinp hlinq _ _ hBm' hCm'
  have hBmCm : Bm = Cm := by
    funext x y
    simpa using congrFun (congrFun hBC (-x)) (-y)
  exact (tendsto_passExcess_of_isBigeodesic ω p q hp hq).2 Bp Bm Cp Cm hBp hBm hCp hCm hBpCp hBmCm y hy

end AhlbergHoffman.Ordinary.SameSlopeZeroExcessAux
