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

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- The complete numeric evidence is assembled from the individual clauses. -/
theorem ordered_numeric :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
  AhlbergHoffman.Strict.R415.Closure.numericTarget hPF hp hMoment hμ := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  constructor
  · intro x11
    exact @numeric_1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  · constructor
    · intro x11 x12
      constructor
      · exact @numeric_2 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_3 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_4 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_8 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_13 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_14 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_15 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_17 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_19 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_20 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_21 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_22 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · exact @numeric_23 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    · constructor
      · intro x11 x12
        constructor
        · exact @numeric_24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
        · constructor
          · exact @numeric_25 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
          · exact @numeric_26 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      · constructor
        · intro x11
          constructor
          · exact @numeric_27 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
          · exact @numeric_28 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
          · exact @numeric_29 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
          · constructor
            · constructor
              · exact @numeric_30 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
              · exact @numeric_31 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
            · exact @numeric_32 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
            · exact @numeric_33 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
          · exact @numeric_34 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
          · exact @numeric_35 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
        · constructor
          · intro x11
            exact @numeric_36 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
          · constructor
            · intro x11 x12
              constructor
              · exact @numeric_37 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
              · constructor
                · exact @numeric_38 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                · constructor
                  · exact @numeric_39 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                  · constructor
                    · exact @numeric_40 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                    · constructor
                      · exact @numeric_41 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                      · constructor
                        · exact @numeric_42 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                        · constructor
                          · exact @numeric_43 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                          · constructor
                            · exact @numeric_44 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                            · constructor
                              · exact @numeric_45 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                              · constructor
                                · exact @numeric_46 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                · constructor
                                  · exact @numeric_47 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                  · constructor
                                    · exact @numeric_48 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                    · constructor
                                      · exact @numeric_49 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                      · constructor
                                        · exact @numeric_50 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                        · constructor
                                          · exact @numeric_51 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                          · constructor
                                            · exact @numeric_52 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                            · constructor
                                              · exact @numeric_53 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                              · constructor
                                                · exact @numeric_54 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                · constructor
                                                  · exact @numeric_55 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                  · constructor
                                                    · exact @numeric_56 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                    · constructor
                                                      · exact @numeric_57 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                      · constructor
                                                        · exact @numeric_58 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                        · constructor
                                                          · exact @numeric_59 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                          · constructor
                                                            · exact @numeric_60 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                            · constructor
                                                              · exact @numeric_61 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                              · constructor
                                                                · exact @numeric_62 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                                · exact @numeric_63 @source_threshold_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
            · constructor
              · intro x11 x12
                constructor
                · exact @numeric_64 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                · exact @numeric_65 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
              · constructor
                · intro x11
                  constructor
                  · exact @numeric_66 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                  · exact @numeric_67 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                · constructor
                  · intro x11 x12 x13
                    constructor
                    · exact @numeric_68 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                    · constructor
                      · exact @numeric_69 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                      · constructor
                        · exact @numeric_70 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                        · constructor
                          · exact @numeric_71 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                          · constructor
                            · exact @numeric_72 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                            · constructor
                              · exact @numeric_73 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                              · constructor
                                · exact @numeric_74 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                · constructor
                                  · exact @numeric_75 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                  · constructor
                                    · exact @numeric_76 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                    · constructor
                                      · exact @numeric_77 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                      · constructor
                                        · exact @numeric_78 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                        · exact @numeric_79 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                  · constructor
                    · intro x11 x12 x13
                      exact @numeric_80 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                    · constructor
                      · intro x11 x12 x13
                        constructor
                        · exact @numeric_81 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                        · constructor
                          · exact @numeric_82 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                          · exact @numeric_83 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                      · constructor
                        · intro x11 x12 x13
                          constructor
                          · exact @numeric_84 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                          · constructor
                            · exact @numeric_85 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                            · constructor
                              · exact @numeric_86 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                              · constructor
                                · exact @numeric_87 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                · constructor
                                  · exact @numeric_88 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                  · constructor
                                    · exact @numeric_89 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                    · constructor
                                      · exact @numeric_90 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                      · constructor
                                        · exact @numeric_91 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                        · constructor
                                          · exact @numeric_92 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                          · constructor
                                            · exact @numeric_93 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                            · constructor
                                              · exact @numeric_94 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                              · constructor
                                                · intro x14 x15
                                                  exact @numeric_95 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                                · constructor
                                                  · exact @numeric_96 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                  · constructor
                                                    · exact @numeric_97 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                    · constructor
                                                      · exact @numeric_98 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                      · constructor
                                                        · exact @numeric_99 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                        · constructor
                                                          · exact @numeric_100 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                          · constructor
                                                            · exact @numeric_101 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                            · constructor
                                                              · exact @numeric_102 @source_extreme_modulus_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                              · constructor
                                                                · exact @numeric_103 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                · constructor
                                                                  · exact @numeric_104 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                  · constructor
                                                                    · exact @numeric_105 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                    · constructor
                                                                      · exact @numeric_106 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                      · constructor
                                                                        · exact @numeric_107 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                        · constructor
                                                                          · exact @numeric_108 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                          · constructor
                                                                            · exact @numeric_109 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                            · constructor
                                                                              · exact @numeric_110 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                              · constructor
                                                                                · exact @numeric_111 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                · constructor
                                                                                  · exact @numeric_112 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                  · constructor
                                                                                    · exact @numeric_113 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                    · constructor
                                                                                      · exact @numeric_114 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                      · constructor
                                                                                        · exact @numeric_115 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                        · constructor
                                                                                          · exact @numeric_116 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                          · constructor
                                                                                            · exact @numeric_117 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                            · constructor
                                                                                              · exact @numeric_118 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                              · constructor
                                                                                                · exact @numeric_119 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                · constructor
                                                                                                  · exact @numeric_120 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                  · constructor
                                                                                                    · exact @numeric_121 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                    · constructor
                                                                                                      · exact @numeric_122 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                      · constructor
                                                                                                        · exact @numeric_123 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                        · constructor
                                                                                                          · exact @numeric_124 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                          · constructor
                                                                                                            · exact @numeric_125 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                            · constructor
                                                                                                              · intro x14 x15 x16 x17
                                                                                                                exact @numeric_126 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                                                                                              · constructor
                                                                                                                · exact @numeric_127 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                · constructor
                                                                                                                  · exact @numeric_128 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                  · constructor
                                                                                                                    · exact @numeric_129 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                    · constructor
                                                                                                                      · exact @numeric_130 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                      · constructor
                                                                                                                        · exact @numeric_131 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                        · constructor
                                                                                                                          · exact @numeric_132 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                          · constructor
                                                                                                                            · exact @numeric_133 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                            · constructor
                                                                                                                              · exact @numeric_134 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                              · constructor
                                                                                                                                · exact @numeric_135 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                · constructor
                                                                                                                                  · intro x14 x15
                                                                                                                                    constructor
                                                                                                                                    · exact @numeric_136 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                                                                                                                    · exact @numeric_137 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                                                                                                                  · constructor
                                                                                                                                    · intro x14 x15
                                                                                                                                      exact @numeric_138 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                                                                                                                    · constructor
                                                                                                                                      · intro x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                                                                                                                                        exact @numeric_139 @source_extreme_modulus_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                                                                                                                                      · constructor
                                                                                                                                        · intro x14
                                                                                                                                          exact @numeric_140 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
                                                                                                                                        · constructor
                                                                                                                                          · exact @numeric_141 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                          · constructor
                                                                                                                                            · exact @numeric_142 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                            · constructor
                                                                                                                                              · intro x14 x15 x16
                                                                                                                                                exact @numeric_143 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
                                                                                                                                              · constructor
                                                                                                                                                · exact @numeric_144 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                                · constructor
                                                                                                                                                  · exact @numeric_145 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                                  · constructor
                                                                                                                                                    · exact @numeric_146 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                                    · constructor
                                                                                                                                                      · exact @numeric_147 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                                      · constructor
                                                                                                                                                        · intro x14 x15
                                                                                                                                                          exact @numeric_148 @source_cone_margin_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                                                                                                                                        · constructor
                                                                                                                                                          · exact @numeric_149 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                                          · constructor
                                                                                                                                                            · exact @numeric_150 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                                                                                                                                                            · exact @numeric_151 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                        · constructor
                          · intro x11 x12 x13
                            exact @numeric_152 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
                          · constructor
                            · intro x11 x12 x13 x14 x15
                              constructor
                              · constructor
                                · exact @numeric_153 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                · exact @numeric_154 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                · exact @numeric_155 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                · exact @numeric_156 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                · exact @numeric_157 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                · exact @numeric_158 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                              · constructor
                                · exact @numeric_159 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                · constructor
                                  · exact @numeric_160 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                  · constructor
                                    · exact @numeric_161 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                    · constructor
                                      · exact @numeric_162 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                      · constructor
                                        · exact @numeric_163 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                        · constructor
                                          · exact @numeric_164 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                          · constructor
                                            · exact @numeric_165 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                            · constructor
                                              · exact @numeric_166 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                              · constructor
                                                · exact @numeric_167 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                                · constructor
                                                  · exact @numeric_168 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
                                                  · intro x16
                                                    exact @numeric_169 @source_frame_exists x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
                            · intro x11 x12
                              constructor
                              · exact @numeric_170 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                              · constructor
                                · exact @numeric_171 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                · constructor
                                  · exact @numeric_172 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                  · constructor
                                    · exact @numeric_173 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                    · constructor
                                      · exact @numeric_174 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                      · constructor
                                        · exact @numeric_175 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                        · constructor
                                          · exact @numeric_176 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                          · constructor
                                            · exact @numeric_177 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                            · constructor
                                              · exact @numeric_178 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                              · constructor
                                                · exact @numeric_179 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                · constructor
                                                  · exact @numeric_180 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                  · constructor
                                                    · exact @numeric_181 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                    · constructor
                                                      · exact @numeric_182 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                      · constructor
                                                        · exact @numeric_183 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                        · constructor
                                                          · exact @numeric_184 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                                          · exact @numeric_185 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12

end AhlbergHoffman.Strict.R415.Closure
