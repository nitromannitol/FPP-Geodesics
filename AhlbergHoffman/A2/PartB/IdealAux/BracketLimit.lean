/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrap

/-!
# Point-to-`G(y)` limits carry the bit

Pathwise: with compatible rooted infima and confined late witnesses of the ideal bit on both
references, every prefix limit from `x` toward `G y` carries the bit. The planar bracketing
property is proved by the geodesic trap, and the rooted infimum together with the favorable
comparison identifies the limit with `G x`.
-/

@[expose] public section

open Set Filter
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The planar bracketing property in a compatible metric environment: for a `G`-ray from `y` whose end is
strictly inside the sector at `x`, there is a box radius beyond which late `G`-rays starting on
the two references and confined to the closed sector bracket, in the cut order at the exterior
reference, every prefix limit of point-to-`G y` geodesics from `x`. -/
def PlanarBracket (ω : Config) (FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  ∀ 𝒰 : Set (ℕ → ℤ × ℤ), CompatEnv ω 𝒰 FL FU FE G →
    (∀ x i n, G (G x i) n = G x (i + n)) →
    ∀ x y : ℤ × ℤ, ¬ Coalesce (G y) (FL x) → ¬ Coalesce (G y) (FU x) →
    ∃ R : ℕ, ∀ a b : ℕ → ℤ × ℤ, (∃ w, a = G w) → (∃ w, b = G w) →
      (∃ i, a 0 = FL x i) → (∃ i, b 0 = FU x i) →
      EndsIcc (FL x) (FU x) a → EndsIcc (FL x) (FU x) b →
      (∀ n, Late.InSector (FL x) (FU x) (a n)) →
      (∀ n, Late.InSector (FL x) (FU x) (b n)) →
      (∀ i, (R : ℤ) < max |(a i).1| |(a i).2|) →
      (∀ i, (R : ℤ) < max |(b i).1| |(b i).2|) →
      ∀ k, IsGeodesicPrefixLimit ω x (G y) k →
        (Coalesce a k ∨ EndsCCW (FE x) a k) ∧ (Coalesce k b ∨ EndsCCW (FE x) k b)

/-- The environment-scoped bracketing property is a theorem. -/
theorem planarBracket {ω : Config} {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} :
    PlanarBracket ω FL FU FE G := fun _ env hcompat => planar_bracket_of_env env hcompat

/-- Confined late witnesses for the class of `G`-rays and the property `Pr`. -/
def LateWitnesses (FL FU G : ℤ × ℤ → ℕ → ℤ × ℤ) (Pr : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ (x : ℤ × ℤ) (R M : ℕ),
    (∃ k ≥ M, ∃ g ∈ {g | ∃ w, g = G w}, g ∈ Pr ∧ g 0 = FL x k ∧ EndsIcc (FL x) (FU x) g ∧
      (∀ n, Late.InSector (FL x) (FU x) (g n)) ∧
      ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
    ∃ k ≥ M, ∃ g ∈ {g | ∃ w, g = G w}, g ∈ Pr ∧ g 0 = FU x k ∧ EndsIcc (FL x) (FU x) g ∧
      (∀ n, Late.InSector (FL x) (FU x) (g n)) ∧
      ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|

theorem endsCCW_congr_snd {E g g' h : ℕ → ℤ × ℤ} (hc : Coalesce g g') (ho : EndsCCW E g h) :
    EndsCCW E g' h :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 ho.rotate).rotate.rotate

theorem endsCCW_congr_thd {E g h h' : ℕ → ℤ × ℤ} (hc : Coalesce h h') (ho : EndsCCW E g h) :
    EndsCCW E g h' :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 ho.rotate.rotate).rotate

section Pointwise

variable {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)} {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
  {Pr : Set (ℕ → ℤ × ℤ)} {β : Bool}

/-- Prefix limits toward a `G`-ray strictly inside the sector carry the bit. -/
theorem limit_bit (env : CompatEnv ω 𝒰 FL FU FE G) (hbit : ∀ x, G x ∈ 𝒰 ↔ β = true)
    (hcompat : ∀ x i n, G (G x i) n = G x (i + n)) (hw : LateWitnesses FL FU G Pr)
    {x y : ℤ × ℤ} (hnL : ¬ Coalesce (G y) (FL x)) (hnU : ¬ Coalesce (G y) (FU x))
    {k : ℕ → ℤ × ℤ} (hk : IsGeodesicPrefixLimit ω x (G y) k)
    (hksec : EndsIcc (FL x) (FU x) k) : k ∈ 𝒰 ↔ β = true := by
  obtain ⟨R, hR⟩ := planarBracket 𝒰 env hcompat x y hnL hnU
  obtain ⟨⟨ja, -, a, ⟨wa, rfl⟩, -, ha0, hasec, haconf, haR⟩,
    ⟨jb, -, b, ⟨wb, rfl⟩, -, hb0, hbsec, hbconf, hbR⟩⟩ := hw x R 0
  obtain ⟨hak, hkb⟩ := hR (G wa) (G wb) ⟨wa, rfl⟩ ⟨wb, rfl⟩ ⟨ja, ha0⟩ ⟨jb, hb0⟩ hasec hbsec
    haconf hbconf haR hbR k hk
  have hkray : k ∈ rays ω x := Transfer.mem_rays_of_prefixLimit hk
  have hka : (G wa) ∈ rays ω (G wa 0) := by
    rw [(env.hG wa).1.1]; exact (env.hG wa).1
  have hkb' : (G wb) ∈ rays ω (G wb 0) := by
    rw [(env.hG wb).1.1]; exact (env.hG wb).1
  have hkx : k ∈ rays ω (k 0) := by rw [hkray.1]; exact hkray
  cases β
  · simp only [Bool.false_eq_true, iff_false]
    intro hk𝒰
    have hb𝒰 : G wb ∉ 𝒰 := fun h => by simpa using (hbit wb).1 h
    rcases hkb with hc | ho
    · exact hb𝒰 ((env.tail k (G wb) hkx hkb' hc).1 hk𝒰)
    · refine hb𝒰 (env.up k hk𝒰 (G wb) hkb' ?_ ?_)
      · rw [(env.hG wb).1.1]; exact (env.hG wb).2.1
      · rw [hkray.1]; exact ho
  · simp only [iff_true]
    have ha𝒰 : G wa ∈ 𝒰 := (hbit wa).2 rfl
    rcases hak with hc | ho
    · exact (env.tail (G wa) k hka hkx hc).1 ha𝒰
    · refine env.up (G wa) ha𝒰 k hkx ?_ ?_
      · rw [hkray.1]; exact hksec
      · rw [(env.hG wa).1.1]
        exact (PartA.endsCCW_congr_coalesce_aux (env.Ec x wa)).1 ho

/-- A ray from the root outside the ideal lies at or below the rooted infimum. -/
theorem le_infimum_of_not_mem (env : CompatEnv ω 𝒰 FL FU FE G) {x : ℤ × ℤ}
    {k : ℕ → ℤ × ℤ} (hk : k ∈ rays ω x) (hsec : EndsIcc (FL x) (FU x) k) (hk𝒰 : k ∉ 𝒰) :
    k = G x ∨ EndsCCW (FE x) k (G x) := by
  have hω := env.metric
  obtain ⟨hLx, hUx, hEx⟩ := env.refs x
  obtain ⟨hGx, hGxsec, happrox, -⟩ := env.hG x
  by_contra hcon
  push Not at hcon
  have hkE : k ≠ FE x := fun he =>
    not_endsIcc_exterior hω hLx hUx hEx (env.ext x) (he ▸ hsec)
  have hGE : G x ≠ FE x := fun he =>
    not_endsIcc_exterior hω hLx hUx hEx (env.ext x) (he ▸ hGxsec)
  rcases cut_order_total hω hEx hk hGx hkE hGE with (h | h) | (h | h)
  · exact hcon.1 h
  · exact hcon.2 h
  · exact hcon.1 h.symm
  · obtain ⟨g, hg𝒰, hgx, hgag⟩ :=
      happrox (max (splitIndex (FE x) (G x)) (splitIndex k (G x)) + 1)
    have hgk : EndsCCW (FE x) g k :=
      (endsCCW_iff_of_agreeUpTo hω hEx hk hGx hgx (Ne.symm hGE) hcon.1 hgag).2 h
    refine hk𝒰 (env.up g hg𝒰 k (by rw [hk.1]; exact hk) (by rw [hk.1]; exact hsec) ?_)
    rw [hgx.1]
    exact hgk

variable (env : CompatEnv ω 𝒰 FL FU FE G) (hUmem : ∀ x, FU x ∈ 𝒰)
  (hbit : ∀ x, G x ∈ 𝒰 ↔ β = true) (hcompat : ∀ x i n, G (G x i) n = G x (i + n))
  (hw : LateWitnesses FL FU G Pr)

include env hbit hcompat hw in
/-- Bit true: the point-to-`G y` limit equals `G x` when `G y` is strictly below `G x`. -/
theorem limit_eq_of_lt_true (hβ : β = true) {x y : ℤ × ℤ}
    (hxy : EndsCCW (FE x) (G y) (G x)) {k : ℕ → ℤ × ℤ}
    (hk : IsGeodesicPrefixLimit ω x (G y) k) : k = G x := by
  have hω := env.metric
  obtain ⟨hLx, hUx, hEx⟩ := env.refs x
  obtain ⟨hGx, hGxsec, -, hGxmin⟩ := env.hG x
  have hGy : G y ∈ rays ω y := (env.hG y).1
  have hGysec : EndsIcc (FL x) (FU x) (G y) :=
    endsIcc_congr_coalesce (env.Lc y x) (env.Uc y x) ⟨0, 0, fun _ => rfl⟩ (env.hG y).2.1
  have hGy𝒰 : G y ∈ 𝒰 := (hbit y).2 hβ
  have hnL : ¬ Coalesce (G y) (FL x) := fun hc =>
    env.notL x ((env.tail (G y) (FL x) (by rw [hGy.1]; exact hGy)
      (by rw [hLx.1]; exact hLx) hc).1 hGy𝒰)
  have hnU : ¬ Coalesce (G y) (FU x) := fun hc =>
    not_cut_FU_lt env hGx hGxsec (endsCCW_congr_snd hc hxy)
  have hbetween : EndsCCW (FL x) (G y) (FU x) := by
    rcases hGysec with hc | hc | ho
    · exact (hnL hc).elim
    · exact (hnU hc).elim
    · exact ho
  have hksec : EndsIcc (FL x) (FU x) k := by
    rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω hLx hUx hGy hbetween hk with
      h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hk𝒰 : k ∈ 𝒰 := (limit_bit env hbit hcompat hw hnL hnU hk hksec).2 hβ
  have hkray : k ∈ rays ω x := Transfer.mem_rays_of_prefixLimit hk
  have hLGx : EndsCCW (FE x) (FL x) (G x) :=
    cut_FL_lt_of_endsIcc env hGx hGxsec (fun he => env.notL x (he ▸ (hbit x).2 hβ))
  have hLGy : EndsCCW (FE x) (FL x) (G y) := cut_FL_lt (env.ext x) hbetween
  have hrb : EndsCCW (FL x) (G y) (G x) := Transfer.endsCCW_trans_at_cut hLGy hxy
  rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω hLx hGx hGy hrb hk with
    hc | hc | ho
  · exact (env.notL x ((eq_of_coalesce_of_mem_rays hω hkray hLx hc) ▸ hk𝒰)).elim
  · exact eq_of_coalesce_of_mem_rays hω hkray hGx hc
  · obtain ⟨-, hkG⟩ := cut_of_cyc hω hEx hLx hkray hGx hLGx ho
    rcases hGxmin k hk𝒰 hkray with he | hlt
    · exact he.symm
    · exact (hkG.not_swap hlt).elim

include env hUmem hbit hcompat hw in
/-- Bit false: the point-to-`G y` limit equals `G x` when `G y` is strictly above `G x`. -/
theorem limit_eq_of_lt_false (hβ : β = false) {x y : ℤ × ℤ}
    (hxy : EndsCCW (FE x) (G x) (G y)) {k : ℕ → ℤ × ℤ}
    (hk : IsGeodesicPrefixLimit ω x (G y) k) : k = G x := by
  have hω := env.metric
  obtain ⟨hLx, hUx, hEx⟩ := env.refs x
  obtain ⟨hGx, hGxsec, -, -⟩ := env.hG x
  have hGy : G y ∈ rays ω y := (env.hG y).1
  have hGysec : EndsIcc (FL x) (FU x) (G y) :=
    endsIcc_congr_coalesce (env.Lc y x) (env.Uc y x) ⟨0, 0, fun _ => rfl⟩ (env.hG y).2.1
  have hnotmem : ∀ z, G z ∉ 𝒰 := fun z h => by simpa [hβ] using (hbit z).1 h
  have hnL : ¬ Coalesce (G y) (FL x) := fun hc =>
    not_cut_lt_FL env hGx hGxsec (endsCCW_congr_thd hc hxy)
  have hnU : ¬ Coalesce (G y) (FU x) := fun hc =>
    hnotmem y ((env.tail (G y) (FU x) (by rw [hGy.1]; exact hGy)
      (by rw [hUx.1]; exact hUx) hc).2 (hUmem x))
  have hbetween : EndsCCW (FL x) (G y) (FU x) := by
    rcases hGysec with hc | hc | ho
    · exact (hnL hc).elim
    · exact (hnU hc).elim
    · exact ho
  have hksec : EndsIcc (FL x) (FU x) k := by
    rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω hLx hUx hGy hbetween hk with
      h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hkray : k ∈ rays ω x := Transfer.mem_rays_of_prefixLimit hk
  have hk𝒰 : k ∉ 𝒰 := fun h => by
    simpa [hβ] using (limit_bit env hbit hcompat hw hnL hnU hk hksec).1 h
  have hkle := le_infimum_of_not_mem env hkray hksec hk𝒰
  have hGU : G x ≠ FU x := fun he => hnotmem x (he ▸ hUmem x)
  have hGxU : EndsCCW (FE x) (G x) (FU x) := cut_lt_FU_of_endsIcc env hGx hGxsec hGU
  have hGyU : EndsCCW (FE x) (G y) (FU x) := cut_lt_FU (env.ext x) hbetween
  have hrb : EndsCCW (G x) (G y) (FU x) := Transfer.endsCCW_trans_at_cut hxy hGyU
  rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω hGx hUx hGy hrb hk with
    hc | hc | ho
  · exact eq_of_coalesce_of_mem_rays hω hkray hGx hc
  · exact (hk𝒰 ((eq_of_coalesce_of_mem_rays hω hkray hUx hc) ▸ hUmem x)).elim
  · obtain ⟨hGk, -⟩ := cut_of_cyc hω hEx hGx hkray hUx hGxU ho
    rcases hkle with he | hlt
    · exact he
    · exact (hGk.not_swap hlt).elim

include env hUmem hbit hcompat hw in
/-- The bracketing step at one configuration: favorable comparison identifies every
point-to-`G y` prefix limit from `x` with `G x`. -/
theorem limit_eq_of_favorable {x y : ℤ × ℤ}
    (hFav : if β then Coalesce (G y) (G x) ∨ EndsCCW (FE 0) (G y) (G x)
      else Coalesce (G y) (G x) ∨ EndsCCW (FE 0) (G x) (G y))
    {k : ℕ → ℤ × ℤ} (hk : IsGeodesicPrefixLimit ω x (G y) k) : k = G x := by
  have hGx : G x ∈ rays ω x := (env.hG x).1
  cases β
  · change Coalesce (G y) (G x) ∨ EndsCCW (FE 0) (G x) (G y) at hFav
    rcases hFav with hc | ho
    · exact prefixLimit_eq_of_coalesce env.metric hGx hc hk
    · exact limit_eq_of_lt_false env hUmem hbit hcompat hw rfl
        ((PartA.endsCCW_congr_coalesce_aux (env.Ec 0 x)).1 ho) hk
  · change Coalesce (G y) (G x) ∨ EndsCCW (FE 0) (G y) (G x) at hFav
    rcases hFav with hc | ho
    · exact prefixLimit_eq_of_coalesce env.metric hGx hc hk
    · exact limit_eq_of_lt_true env hbit hcompat hw rfl
        ((PartA.endsCCW_congr_coalesce_aux (env.Ec 0 x)).1 ho) hk

end Pointwise

end AhlbergHoffman.A2.PartB.Ideal
