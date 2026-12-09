/-
Axiom audit: every public theorem depends only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no custom axioms).
`#guard_msgs` makes the build fail if the reported axiom set changes.
-/
module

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

/-- info: 'SurplusTriangle.achievable_iff_mem_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievable_iff_mem_triangle

/-- info: 'SurplusTriangle.achievableSet_eq_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievableSet_eq_triangle

/-- info: 'SurplusTriangle.achievable_of_mem_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievable_of_mem_triangle

/-- info: 'SurplusTriangle.exists_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.exists_decomposition

/-- info: 'SurplusTriangle.exists_equalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.exists_equalRevenue

/-- info: 'SurplusTriangle.achievable_minCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievable_minCorner

/-- info: 'SurplusTriangle.achievable_consumerCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievable_consumerCorner

/-- info: 'SurplusTriangle.achievable_fullRevelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievable_fullRevelation

/-- info: 'SurplusTriangle.revenueAt_le_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.revenueAt_le_exists

/-- info: 'SurplusTriangle.Example123.achievable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.Example123.achievable_iff

/-- info: 'SurplusTriangle.achievableReal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievableReal_iff

/-- info: 'SurplusTriangle.achievableReal_iff_mem_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.achievableReal_iff_mem_triangle

/-- info: 'SurplusTriangle.direct_of_monopolyProfit_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.direct_of_monopolyProfit_lt

/-- info: 'SurplusTriangle.exists_eq_consumerSurplus_of_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.exists_eq_consumerSurplus_of_direct

/-- info: 'SurplusTriangle.kuwahara_prop1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.kuwahara_prop1

/-- info: 'SurplusTriangle.direct_of_profit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.direct_of_profit_eq

/-- info: 'SurplusTriangle.kuwahara_theorem2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SurplusTriangle.kuwahara_theorem2
