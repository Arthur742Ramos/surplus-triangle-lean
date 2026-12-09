/-
Axiom audit: every public theorem depends only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no custom axioms).
`#guard_msgs` makes the build fail if the reported axiom set changes.
-/
import SurplusTriangle

/-- info: 'SurplusTriangle.achievable_mem_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievable_mem_triangle

/-- info: 'SurplusTriangle.achievable_of_randomized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievable_of_randomized

/-- info: 'SurplusTriangle.Kuwahara.kuwahara_example1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.Kuwahara.kuwahara_example1

/-- info: 'SurplusTriangle.Kuwahara.kuwahara_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.Kuwahara.kuwahara_labelled

/-- info: 'SurplusTriangle.Kuwahara.kuwahara_surplus_mem_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.Kuwahara.kuwahara_surplus_mem_triangle
