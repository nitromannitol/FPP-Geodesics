/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Numeric.Clauses1
public import AhlbergHoffman.Strict.R415.Closure.Numeric.Clauses2
public import AhlbergHoffman.Strict.R415.Closure.Numeric.Clauses3
public import AhlbergHoffman.Strict.R415.Closure.Numeric.Clauses4
public import AhlbergHoffman.Strict.R415.Closure.Numeric.Clauses5

public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction
public import AhlbergHoffman.Strict.R415.Closure.Ports.P032
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O041
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.UnmarkedSource

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `source_unmarked_link_sum`. -/
theorem source_unmarked_link_sum_obligation
    (hP032 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_sum_rowValue_le)
    (hO041 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.unmarked_endpoint_wall_contact)
    (_hAddedN001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_1)
    (_hAddedN002 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_2)
    (_hAddedN003 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_3)
    (_hAddedN004 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_4)
    (_hAddedN005 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_5)
    (_hAddedN006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_6)
    (_hAddedN007 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_7)
    (_hAddedN008 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_8)
    (_hAddedN009 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_9)
    (_hAddedN010 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_10)
    (_hAddedN011 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_11)
    (_hAddedN012 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_12)
    (_hAddedN013 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_13)
    (_hAddedN014 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_14)
    (_hAddedN015 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_15)
    (_hAddedN016 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_16)
    (_hAddedN017 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_17)
    (_hAddedN018 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_18)
    (_hAddedN019 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_19)
    (_hAddedN020 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_20)
    (_hAddedN021 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_21)
    (_hAddedN022 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_22)
    (_hAddedN023 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_23)
    (_hAddedN024 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_24)
    (_hAddedN025 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_25)
    (_hAddedN026 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_26)
    (_hAddedN027 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_27)
    (_hAddedN028 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_28)
    (_hAddedN029 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_29)
    (_hAddedN030 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_30)
    (_hAddedN031 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_31)
    (_hAddedN032 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_32)
    (_hAddedN033 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_33)
    (_hAddedN034 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_34)
    (_hAddedN035 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_35)
    (_hAddedN036 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_36)
    (_hAddedN037 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_37)
    (_hAddedN038 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_38)
    (_hAddedN039 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_39)
    (_hAddedN040 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_40)
    (_hAddedN041 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_41)
    (_hAddedN042 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_42)
    (_hAddedN043 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_43)
    (_hAddedN044 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_44)
    (_hAddedN045 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_45)
    (_hAddedN046 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_46)
    (_hAddedN047 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_47)
    (_hAddedN048 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_48)
    (_hAddedN049 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_49)
    (_hAddedN050 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_50)
    (_hAddedN051 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_51)
    (_hAddedN052 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_52)
    (_hAddedN053 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_53)
    (_hAddedN054 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_54)
    (_hAddedN055 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_55)
    (_hAddedN056 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_56)
    (_hAddedN057 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_57)
    (_hAddedN058 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_58)
    (_hAddedN059 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_59)
    (_hAddedN060 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_60)
    (_hAddedN061 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_61)
    (_hAddedN062 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_62)
    (_hAddedN063 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_63)
    (_hAddedN064 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_64)
    (_hAddedN065 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_65)
    (_hAddedN066 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_66)
    (_hAddedN067 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_67)
    (_hAddedN068 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_68)
    (_hAddedN069 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_69)
    (_hAddedN070 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_70)
    (_hAddedN071 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_71)
    (_hAddedN072 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_72)
    (_hAddedN073 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_73)
    (_hAddedN074 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_74)
    (_hAddedN075 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_75)
    (_hAddedN076 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_76)
    (_hAddedN077 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_77)
    (_hAddedN078 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_78)
    (_hAddedN079 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_79)
    (_hAddedN080 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_80)
    (_hAddedN081 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_81)
    (_hAddedN082 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_82)
    (_hAddedN083 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_83)
    (_hAddedN084 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_84)
    (_hAddedN085 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_85)
    (_hAddedN086 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_86)
    (_hAddedN087 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_87)
    (_hAddedN088 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_88)
    (_hAddedN089 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_89)
    (_hAddedN090 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_90)
    (_hAddedN091 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_91)
    (_hAddedN092 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_92)
    (_hAddedN093 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_93)
    (_hAddedN094 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_94)
    (_hAddedN095 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_95)
    (_hAddedN096 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_96)
    (_hAddedN097 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_97)
    (_hAddedN098 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_98)
    (_hAddedN099 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_99)
    (_hAddedN100 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_100)
    (_hAddedN101 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_101)
    (_hAddedN102 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_102)
    (_hAddedN103 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_103)
    (_hAddedN104 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_104)
    (_hAddedN105 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_105)
    (_hAddedN106 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_106)
    (_hAddedN107 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_107)
    (_hAddedN108 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_108)
    (_hAddedN109 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_109)
    (_hAddedN110 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_110)
    (_hAddedN111 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_111)
    (_hAddedN112 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_112)
    (_hAddedN113 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_113)
    (_hAddedN114 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_114)
    (_hAddedN115 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_115)
    (_hAddedN116 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_116)
    (_hAddedN117 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_117)
    (_hAddedN118 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_118)
    (_hAddedN119 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_119)
    (_hAddedN120 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_120)
    (_hAddedN121 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_121)
    (_hAddedN122 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_122)
    (_hAddedN123 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_123)
    (_hAddedN124 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_124)
    (_hAddedN125 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_125)
    (_hAddedN126 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_126)
    (_hAddedN127 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_127)
    (_hAddedN128 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_128)
    (_hAddedN129 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_129)
    (_hAddedN130 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_130)
    (_hAddedN131 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_131)
    (_hAddedN132 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_132)
    (_hAddedN133 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_133)
    (_hAddedN134 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_134)
    (_hAddedN135 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_135)
    (_hAddedN136 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_136)
    (_hAddedN137 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_137)
    (_hAddedN138 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_138)
    (_hAddedN139 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_139)
    (_hAddedN140 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_140)
    (_hAddedN141 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_141)
    (_hAddedN142 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_142)
    (_hAddedN143 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_143)
    (_hAddedN144 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_144)
    (_hAddedN145 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_145)
    (_hAddedN146 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_146)
    (_hAddedN147 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_147)
    (_hAddedN148 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_148)
    (_hAddedN149 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_149)
    (_hAddedN150 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_150)
    (_hAddedN151 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_151)
    (_hAddedN152 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_152)
    (_hAddedN153 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_153)
    (_hAddedN154 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_154)
    (_hAddedN155 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_155)
    (_hAddedN156 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_156)
    (_hAddedN157 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_157)
    (_hAddedN158 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_158)
    (_hAddedN159 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_159)
    (_hAddedN160 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_160)
    (_hAddedN161 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_161)
    (_hAddedN162 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_162)
    (_hAddedN163 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_163)
    (_hAddedN164 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_164)
    (_hAddedN165 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_165)
    (_hAddedN166 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_166)
    (_hAddedN167 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_167)
    (_hAddedN168 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_168)
    (_hAddedN169 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_169)
    (_hAddedN170 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_170)
    (_hAddedN171 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_171)
    (_hAddedN172 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_172)
    (_hAddedN173 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_173)
    (_hAddedN174 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_174)
    (_hAddedN175 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_175)
    (_hAddedN176 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_176)
    (_hAddedN177 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_177)
    (_hAddedN178 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_178)
    (_hAddedN179 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_179)
    (_hAddedN180 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_180)
    (_hAddedN181 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_181)
    (_hAddedN182 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_182)
    (_hAddedN183 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_183)
    (_hAddedN184 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_184)
    (_hAddedN185 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.numeric_185) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  {t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants}
  (I :
    AhlbergHoffman.Strict.R415.Integrator.Run P p
      (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t))
  (hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (_hinitD :
    (↑((AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC I.hc₀).1 :
        ℕ) ∣
      (↑I.n : ℕ))
  (_hinitN :
    ((AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC I.hc₀).2 ≤
      I.n)
  (o : Fin (2 : ℕ))
  (γ :
    AhlbergHoffman.grid.Walk (0 : ℤ × ℤ)
      (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  (ω : I.Ω) (hω : ω ∈ AhlbergHoffman.Strict.R415.Closure.cutAt hPF hp hMoment hμ I)
  (_hgeo :
    AhlbergHoffman.walkCost (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) γ =
      AhlbergHoffman.passageTime (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) (0 : ℤ × ℤ)
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  (_hlen :
    (↑γ.length : ℝ) ≤
      AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)) *
        AhlbergHoffman.Strict.latticeL1
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  {Mf N : ℕ} (_hMf : (0 : ℕ) < Mf) (_hN : (0 : ℕ) < N)
  (fp :
    AhlbergHoffman.Strict.R415.Geometry.FinePartition
      (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
        (↑(↑I.n : ℕ) : ℝ) γ)
      (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).ϱ (0 : ℝ) (↑γ.length : ℝ) Mf)
  (marks :
    AhlbergHoffman.Strict.R415.Geometry.ExitChain
      (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
        (↑(↑I.n : ℕ) : ℝ) γ)
      (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).K (0 : ℝ) (↑γ.length : ℝ) N)
  (_hres :
    ∀ u ∈ Set.Icc (marks.time (Fin.last N)) (↑γ.length : ℝ),
      Dist.dist
          (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
            (↑(↑I.n : ℕ) : ℝ) γ u)
          (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
            (↑(↑I.n : ℕ) : ℝ) γ (marks.time (Fin.last N))) <
        (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).K),
  have ch := AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o;
  have cuts := AhlbergHoffman.Strict.R415.Closure.cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω (AhlbergHoffman.Strict.R415.Closure.regular_of_cut hPF hp hMoment hμ I hω);
  ∀ i ∈ Finset.range (N - (1 : ℕ)),
    i ∉
        AhlbergHoffman.Strict.R415.Recipes.Extraction.markedSet cuts fp μ ch.Uf (↑I.plan.g.s : ℝ)
          ((1 : ℝ) / (↑(↑I.plan.phaseSize : ℕ) : ℝ)) ch.bb →
      have row :=
        AhlbergHoffman.Strict.R415.Recipes.Extraction.pieceRows cuts fp (↑I.plan.g.s : ℝ)
          ((1 : ℝ) / (↑(↑I.plan.phaseSize : ℕ) : ℝ)) ch.bb i;
      ∑
          ν ∈
            Finset.range
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutColumn cuts (i + (1 : ℕ)) -
                  AhlbergHoffman.Strict.R415.Recipes.Extraction.cutColumn cuts i).toNat,
          AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRowValue hPF hp hMoment hμ I
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o)
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutColumn cuts i + (↑ν : ℤ)) row ω /
            I.β ≤
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.rawCost
                (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) I.f.h γ
                (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts i)
                (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts (i + (1 : ℕ))) -
              AhlbergHoffman.Strict.R415.Closure.phasedRowDatum hPF hp hMoment hμ I o
                (γ.getVert (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts (i + (1 : ℕ)))) row ω +
            AhlbergHoffman.Strict.R415.Closure.phasedRowDatum hPF hp hMoment hμ I o
              (γ.getVert (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts i)) row ω) /
          I.β) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ t I hdiv hfine hinitD hinitN o γ ω hω hgeo hlen Mf N
    hMf hN fp marks hres
  refine fun i hi hnm => ?_
  have hpred : Proofs.PilotCutSelection.FramePred hPF hp hMoment hμ I :=
    Classical.epsilon_spec (source_frame_exists hPF hp hMoment hμ I.f I.request)
  have hreg := regular_of_cut hPF hp hMoment hμ I hω
  have hT := Proofs.PilotCutSelection.roadsTracked_of_regular hPF hp hMoment hμ I hreg o
  have hi' : i < N - 1 := Finset.mem_range.mp hi
  obtain ⟨hxa, hxb⟩ := hO041 hPF hp hMoment hAtom hμ I hdiv hfine hinitD hinitN o γ ω hω hgeo hlen
    hMf hN fp marks hres i hi hnm
  generalize cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg = cuts at hnm hxa hxb ⊢
  have side := Proofs.PilotCutSelection.source_side hPF hp hMoment hμ I hpred o
  have hU := Proofs.PilotCutSelection.half_cone hPF hp hMoment hμ I hpred o
  have hW := Proofs.PilotCutSelection.trackedWall_of_tracked I o hT hdiv
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  obtain ⟨ua, hua⟩ := hxa
  obtain ⟨ub, hub⟩ := hxb
  have hxa' : ∃ u : ℤ, (Recipes.Links.wall I (RealizedAccess.world o)
      (Recipes.Extraction.cutColumn cuts i) ω).1.1 u =
      γ.getVert (Recipes.Extraction.cutVisit cuts i) := ⟨ua, hua.symm⟩
  have hxb' : ∃ u : ℤ, (Recipes.Links.wall I (RealizedAccess.world o)
      (Recipes.Extraction.cutColumn cuts (i + 1)) ω).1.1 u =
      γ.getVert (Recipes.Extraction.cutVisit cuts (i + 1)) := ⟨ub, hub.symm⟩
  have hwindow : (I.plan.g.s : ℝ) / 25 + 2 ≤ ((designAt hPF hp hMoment hμ I o).window : ℝ) := by
    have hw : cutWindow 66 ≤ (designAt hPF hp hMoment hμ I o).window :=
      cutWindow_le_sourceDesign_window _ _ _ _ _
    have hw' : ((cutWindow 66 : ℕ) : ℝ) ≤ ((designAt hPF hp hMoment hμ I o).window : ℝ) := by
      exact_mod_cast hw
    refine le_trans ?_ hw'
    norm_num [cutWindow]
    linarith
  have hdat : ∀ k, (k = i ∨ k = i + 1) → ∀ hx : ∃ u : ℤ, (Recipes.Links.wall I
      (RealizedAccess.world o) (Recipes.Extraction.cutColumn cuts k) ω).1.1 u =
      γ.getVert (Recipes.Extraction.cutVisit cuts k),
      phasedRowDatum hPF hp hMoment hμ I o (γ.getVert (Recipes.Extraction.cutVisit cuts k))
        (Recipes.Extraction.pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ))
          (fineAt hPF hp hMoment hμ I o).bb i) ω =
      phasedEffectiveGauge hPF hp hMoment hμ I (RealizedAccess.world o)
        (Recipes.Extraction.cutColumn cuts k)
        (((Recipes.Extraction.pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ))
          (fineAt hPF hp hMoment hμ I o).bb i : ℤ) : ℝ) / I.plan.phaseSize) ω
        ((Classical.choose hx : ℤ) : ℝ) := by
    intro k hk hx
    have hband := Proofs.PilotCutSelection.cut_band I o γ cuts fp side hi' hnm k hk
    have hw := Proofs.PilotCutSelection.row_window I o hT hdiv
      (Recipes.Extraction.cutColumn cuts k) (Classical.choose hx) (Classical.choose_spec hx) _
      hband
    have hj : ⌊sourceFrame I o ((1 / (I.n : ℝ)) •
        toPlane (γ.getVert (Recipes.Extraction.cutVisit cuts k))) 0 + 1 / 2⌋ =
        Recipes.Extraction.cutColumn cuts k := by
      simp only [Recipes.Extraction.cutColumn, Geometry.walkCoordinates_natCast]
    unfold phasedRowDatum
    simp only [hj]
    split
    · rfl
    · rename_i hc
      exact absurd ⟨hx, hw.trans hwindow⟩ hc
  dsimp only
  rw [hdat i (Or.inl rfl) hxa', hdat (i + 1) (Or.inr rfl) hxb']
  exact Proofs.PilotCutSelection.phased_unmarked_piece_link hPF hp hMoment hμ I hdiv o ω hW γ cuts
    fp side hMf (by norm_num) le_rfl hU hi' hnm (Classical.choose hxa') (Classical.choose hxb')
    (Classical.choose_spec hxa').symm (Classical.choose_spec hxb').symm
    (fun m u Q c hl hr hc => hP032 hPF hp hMoment hμ I _ _ _ ω m u Q c hl hr hc)

/-- Discharge the previously listed source lemmas. -/
theorem source_unmarked_link_sum :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  {t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants}
  (I :
    AhlbergHoffman.Strict.R415.Integrator.Run P p
      (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t))
  (hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (_hinitD :
    (↑((AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC I.hc₀).1 :
        ℕ) ∣
      (↑I.n : ℕ))
  (_hinitN :
    ((AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC I.hc₀).2 ≤
      I.n)
  (o : Fin (2 : ℕ))
  (γ :
    AhlbergHoffman.grid.Walk (0 : ℤ × ℤ)
      (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  (ω : I.Ω) (hω : ω ∈ AhlbergHoffman.Strict.R415.Closure.cutAt hPF hp hMoment hμ I)
  (_hgeo :
    AhlbergHoffman.walkCost (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) γ =
      AhlbergHoffman.passageTime (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) (0 : ℤ × ℤ)
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  (_hlen :
    (↑γ.length : ℝ) ≤
      AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)) *
        AhlbergHoffman.Strict.latticeL1
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  {Mf N : ℕ} (_hMf : (0 : ℕ) < Mf) (_hN : (0 : ℕ) < N)
  (fp :
    AhlbergHoffman.Strict.R415.Geometry.FinePartition
      (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
        (↑(↑I.n : ℕ) : ℝ) γ)
      (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).ϱ (0 : ℝ) (↑γ.length : ℝ) Mf)
  (marks :
    AhlbergHoffman.Strict.R415.Geometry.ExitChain
      (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
        (↑(↑I.n : ℕ) : ℝ) γ)
      (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).K (0 : ℝ) (↑γ.length : ℝ) N)
  (_hres :
    ∀ u ∈ Set.Icc (marks.time (Fin.last N)) (↑γ.length : ℝ),
      Dist.dist
          (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
            (↑(↑I.n : ℕ) : ℝ) γ u)
          (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
            (↑(↑I.n : ℕ) : ℝ) γ (marks.time (Fin.last N))) <
        (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).K),
  have ch := AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o;
  have cuts := AhlbergHoffman.Strict.R415.Closure.cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω (AhlbergHoffman.Strict.R415.Closure.regular_of_cut hPF hp hMoment hμ I hω);
  ∀ i ∈ Finset.range (N - (1 : ℕ)),
    i ∉
        AhlbergHoffman.Strict.R415.Recipes.Extraction.markedSet cuts fp μ ch.Uf (↑I.plan.g.s : ℝ)
          ((1 : ℝ) / (↑(↑I.plan.phaseSize : ℕ) : ℝ)) ch.bb →
      have row :=
        AhlbergHoffman.Strict.R415.Recipes.Extraction.pieceRows cuts fp (↑I.plan.g.s : ℝ)
          ((1 : ℝ) / (↑(↑I.plan.phaseSize : ℕ) : ℝ)) ch.bb i;
      ∑
          ν ∈
            Finset.range
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutColumn cuts (i + (1 : ℕ)) -
                  AhlbergHoffman.Strict.R415.Recipes.Extraction.cutColumn cuts i).toNat,
          AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRowValue hPF hp hMoment hμ I
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o)
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutColumn cuts i + (↑ν : ℤ)) row ω /
            I.β ≤
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.rawCost
                (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) I.f.h γ
                (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts i)
                (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts (i + (1 : ℕ))) -
              AhlbergHoffman.Strict.R415.Closure.phasedRowDatum hPF hp hMoment hμ I o
                (γ.getVert (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts (i + (1 : ℕ)))) row ω +
            AhlbergHoffman.Strict.R415.Closure.phasedRowDatum hPF hp hMoment hμ I o
              (γ.getVert (AhlbergHoffman.Strict.R415.Recipes.Extraction.cutVisit cuts i)) row ω) /
          I.β) :=
  source_unmarked_link_sum_obligation @AhlbergHoffman.Strict.R415.Closure.phased_sum_rowValue_le @AhlbergHoffman.Strict.R415.Closure.unmarked_endpoint_wall_contact @AhlbergHoffman.Strict.R415.Closure.numeric_1 @AhlbergHoffman.Strict.R415.Closure.numeric_2 @AhlbergHoffman.Strict.R415.Closure.numeric_3 @AhlbergHoffman.Strict.R415.Closure.numeric_4 @AhlbergHoffman.Strict.R415.Closure.numeric_5 @AhlbergHoffman.Strict.R415.Closure.numeric_6 @AhlbergHoffman.Strict.R415.Closure.numeric_7 @AhlbergHoffman.Strict.R415.Closure.numeric_8 @AhlbergHoffman.Strict.R415.Closure.numeric_9 @AhlbergHoffman.Strict.R415.Closure.numeric_10 @AhlbergHoffman.Strict.R415.Closure.numeric_11 @AhlbergHoffman.Strict.R415.Closure.numeric_12 @AhlbergHoffman.Strict.R415.Closure.numeric_13 @AhlbergHoffman.Strict.R415.Closure.numeric_14 @AhlbergHoffman.Strict.R415.Closure.numeric_15 @AhlbergHoffman.Strict.R415.Closure.numeric_16 @AhlbergHoffman.Strict.R415.Closure.numeric_17 @AhlbergHoffman.Strict.R415.Closure.numeric_18 @AhlbergHoffman.Strict.R415.Closure.numeric_19 @AhlbergHoffman.Strict.R415.Closure.numeric_20 @AhlbergHoffman.Strict.R415.Closure.numeric_21 @AhlbergHoffman.Strict.R415.Closure.numeric_22 @AhlbergHoffman.Strict.R415.Closure.numeric_23 @AhlbergHoffman.Strict.R415.Closure.numeric_24 @AhlbergHoffman.Strict.R415.Closure.numeric_25 @AhlbergHoffman.Strict.R415.Closure.numeric_26 @AhlbergHoffman.Strict.R415.Closure.numeric_27 @AhlbergHoffman.Strict.R415.Closure.numeric_28 @AhlbergHoffman.Strict.R415.Closure.numeric_29 @AhlbergHoffman.Strict.R415.Closure.numeric_30 @AhlbergHoffman.Strict.R415.Closure.numeric_31 @AhlbergHoffman.Strict.R415.Closure.numeric_32 @AhlbergHoffman.Strict.R415.Closure.numeric_33 @AhlbergHoffman.Strict.R415.Closure.numeric_34 @AhlbergHoffman.Strict.R415.Closure.numeric_35 @AhlbergHoffman.Strict.R415.Closure.numeric_36 @AhlbergHoffman.Strict.R415.Closure.numeric_37 @AhlbergHoffman.Strict.R415.Closure.numeric_38 @AhlbergHoffman.Strict.R415.Closure.numeric_39 @AhlbergHoffman.Strict.R415.Closure.numeric_40 @AhlbergHoffman.Strict.R415.Closure.numeric_41 @AhlbergHoffman.Strict.R415.Closure.numeric_42 @AhlbergHoffman.Strict.R415.Closure.numeric_43 @AhlbergHoffman.Strict.R415.Closure.numeric_44 @AhlbergHoffman.Strict.R415.Closure.numeric_45 @AhlbergHoffman.Strict.R415.Closure.numeric_46 @AhlbergHoffman.Strict.R415.Closure.numeric_47 @AhlbergHoffman.Strict.R415.Closure.numeric_48 @AhlbergHoffman.Strict.R415.Closure.numeric_49 @AhlbergHoffman.Strict.R415.Closure.numeric_50 @AhlbergHoffman.Strict.R415.Closure.numeric_51 @AhlbergHoffman.Strict.R415.Closure.numeric_52 @AhlbergHoffman.Strict.R415.Closure.numeric_53 @AhlbergHoffman.Strict.R415.Closure.numeric_54 @AhlbergHoffman.Strict.R415.Closure.numeric_55 @AhlbergHoffman.Strict.R415.Closure.numeric_56 @AhlbergHoffman.Strict.R415.Closure.numeric_57 @AhlbergHoffman.Strict.R415.Closure.numeric_58 @AhlbergHoffman.Strict.R415.Closure.numeric_59 @AhlbergHoffman.Strict.R415.Closure.numeric_60 @AhlbergHoffman.Strict.R415.Closure.numeric_61 @AhlbergHoffman.Strict.R415.Closure.numeric_62 @AhlbergHoffman.Strict.R415.Closure.numeric_63 @AhlbergHoffman.Strict.R415.Closure.numeric_64 @AhlbergHoffman.Strict.R415.Closure.numeric_65 @AhlbergHoffman.Strict.R415.Closure.numeric_66 @AhlbergHoffman.Strict.R415.Closure.numeric_67 @AhlbergHoffman.Strict.R415.Closure.numeric_68 @AhlbergHoffman.Strict.R415.Closure.numeric_69 @AhlbergHoffman.Strict.R415.Closure.numeric_70 @AhlbergHoffman.Strict.R415.Closure.numeric_71 @AhlbergHoffman.Strict.R415.Closure.numeric_72 @AhlbergHoffman.Strict.R415.Closure.numeric_73 @AhlbergHoffman.Strict.R415.Closure.numeric_74 @AhlbergHoffman.Strict.R415.Closure.numeric_75 @AhlbergHoffman.Strict.R415.Closure.numeric_76 @AhlbergHoffman.Strict.R415.Closure.numeric_77 @AhlbergHoffman.Strict.R415.Closure.numeric_78 @AhlbergHoffman.Strict.R415.Closure.numeric_79 @AhlbergHoffman.Strict.R415.Closure.numeric_80 @AhlbergHoffman.Strict.R415.Closure.numeric_81 @AhlbergHoffman.Strict.R415.Closure.numeric_82 @AhlbergHoffman.Strict.R415.Closure.numeric_83 @AhlbergHoffman.Strict.R415.Closure.numeric_84 @AhlbergHoffman.Strict.R415.Closure.numeric_85 @AhlbergHoffman.Strict.R415.Closure.numeric_86 @AhlbergHoffman.Strict.R415.Closure.numeric_87 @AhlbergHoffman.Strict.R415.Closure.numeric_88 @AhlbergHoffman.Strict.R415.Closure.numeric_89 @AhlbergHoffman.Strict.R415.Closure.numeric_90 @AhlbergHoffman.Strict.R415.Closure.numeric_91 @AhlbergHoffman.Strict.R415.Closure.numeric_92 @AhlbergHoffman.Strict.R415.Closure.numeric_93 @AhlbergHoffman.Strict.R415.Closure.numeric_94 @AhlbergHoffman.Strict.R415.Closure.numeric_95 @AhlbergHoffman.Strict.R415.Closure.numeric_96 @AhlbergHoffman.Strict.R415.Closure.numeric_97 @AhlbergHoffman.Strict.R415.Closure.numeric_98 @AhlbergHoffman.Strict.R415.Closure.numeric_99 @AhlbergHoffman.Strict.R415.Closure.numeric_100 @AhlbergHoffman.Strict.R415.Closure.numeric_101 @AhlbergHoffman.Strict.R415.Closure.numeric_102 @AhlbergHoffman.Strict.R415.Closure.numeric_103 @AhlbergHoffman.Strict.R415.Closure.numeric_104 @AhlbergHoffman.Strict.R415.Closure.numeric_105 @AhlbergHoffman.Strict.R415.Closure.numeric_106 @AhlbergHoffman.Strict.R415.Closure.numeric_107 @AhlbergHoffman.Strict.R415.Closure.numeric_108 @AhlbergHoffman.Strict.R415.Closure.numeric_109 @AhlbergHoffman.Strict.R415.Closure.numeric_110 @AhlbergHoffman.Strict.R415.Closure.numeric_111 @AhlbergHoffman.Strict.R415.Closure.numeric_112 @AhlbergHoffman.Strict.R415.Closure.numeric_113 @AhlbergHoffman.Strict.R415.Closure.numeric_114 @AhlbergHoffman.Strict.R415.Closure.numeric_115 @AhlbergHoffman.Strict.R415.Closure.numeric_116 @AhlbergHoffman.Strict.R415.Closure.numeric_117 @AhlbergHoffman.Strict.R415.Closure.numeric_118 @AhlbergHoffman.Strict.R415.Closure.numeric_119 @AhlbergHoffman.Strict.R415.Closure.numeric_120 @AhlbergHoffman.Strict.R415.Closure.numeric_121 @AhlbergHoffman.Strict.R415.Closure.numeric_122 @AhlbergHoffman.Strict.R415.Closure.numeric_123 @AhlbergHoffman.Strict.R415.Closure.numeric_124 @AhlbergHoffman.Strict.R415.Closure.numeric_125 @AhlbergHoffman.Strict.R415.Closure.numeric_126 @AhlbergHoffman.Strict.R415.Closure.numeric_127 @AhlbergHoffman.Strict.R415.Closure.numeric_128 @AhlbergHoffman.Strict.R415.Closure.numeric_129 @AhlbergHoffman.Strict.R415.Closure.numeric_130 @AhlbergHoffman.Strict.R415.Closure.numeric_131 @AhlbergHoffman.Strict.R415.Closure.numeric_132 @AhlbergHoffman.Strict.R415.Closure.numeric_133 @AhlbergHoffman.Strict.R415.Closure.numeric_134 @AhlbergHoffman.Strict.R415.Closure.numeric_135 @AhlbergHoffman.Strict.R415.Closure.numeric_136 @AhlbergHoffman.Strict.R415.Closure.numeric_137 @AhlbergHoffman.Strict.R415.Closure.numeric_138 @AhlbergHoffman.Strict.R415.Closure.numeric_139 @AhlbergHoffman.Strict.R415.Closure.numeric_140 @AhlbergHoffman.Strict.R415.Closure.numeric_141 @AhlbergHoffman.Strict.R415.Closure.numeric_142 @AhlbergHoffman.Strict.R415.Closure.numeric_143 @AhlbergHoffman.Strict.R415.Closure.numeric_144 @AhlbergHoffman.Strict.R415.Closure.numeric_145 @AhlbergHoffman.Strict.R415.Closure.numeric_146 @AhlbergHoffman.Strict.R415.Closure.numeric_147 @AhlbergHoffman.Strict.R415.Closure.numeric_148 @AhlbergHoffman.Strict.R415.Closure.numeric_149 @AhlbergHoffman.Strict.R415.Closure.numeric_150 @AhlbergHoffman.Strict.R415.Closure.numeric_151 @AhlbergHoffman.Strict.R415.Closure.numeric_152 @AhlbergHoffman.Strict.R415.Closure.numeric_153 @AhlbergHoffman.Strict.R415.Closure.numeric_154 @AhlbergHoffman.Strict.R415.Closure.numeric_155 @AhlbergHoffman.Strict.R415.Closure.numeric_156 @AhlbergHoffman.Strict.R415.Closure.numeric_157 @AhlbergHoffman.Strict.R415.Closure.numeric_158 @AhlbergHoffman.Strict.R415.Closure.numeric_159 @AhlbergHoffman.Strict.R415.Closure.numeric_160 @AhlbergHoffman.Strict.R415.Closure.numeric_161 @AhlbergHoffman.Strict.R415.Closure.numeric_162 @AhlbergHoffman.Strict.R415.Closure.numeric_163 @AhlbergHoffman.Strict.R415.Closure.numeric_164 @AhlbergHoffman.Strict.R415.Closure.numeric_165 @AhlbergHoffman.Strict.R415.Closure.numeric_166 @AhlbergHoffman.Strict.R415.Closure.numeric_167 @AhlbergHoffman.Strict.R415.Closure.numeric_168 @AhlbergHoffman.Strict.R415.Closure.numeric_169 @AhlbergHoffman.Strict.R415.Closure.numeric_170 @AhlbergHoffman.Strict.R415.Closure.numeric_171 @AhlbergHoffman.Strict.R415.Closure.numeric_172 @AhlbergHoffman.Strict.R415.Closure.numeric_173 @AhlbergHoffman.Strict.R415.Closure.numeric_174 @AhlbergHoffman.Strict.R415.Closure.numeric_175 @AhlbergHoffman.Strict.R415.Closure.numeric_176 @AhlbergHoffman.Strict.R415.Closure.numeric_177 @AhlbergHoffman.Strict.R415.Closure.numeric_178 @AhlbergHoffman.Strict.R415.Closure.numeric_179 @AhlbergHoffman.Strict.R415.Closure.numeric_180 @AhlbergHoffman.Strict.R415.Closure.numeric_181 @AhlbergHoffman.Strict.R415.Closure.numeric_182 @AhlbergHoffman.Strict.R415.Closure.numeric_183 @AhlbergHoffman.Strict.R415.Closure.numeric_184 @AhlbergHoffman.Strict.R415.Closure.numeric_185

end AhlbergHoffman.Strict.R415.Closure
