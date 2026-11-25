# Operational semantics after reflection

Teach **Execution** as the second hour of Week 12. The worksheets follow the statement language, countdown loop, big-step derivation, determinism proof, and opening small-step rules in [Brown CS1715’s chapter 9 demo](https://github.com/BrownCS1715/fpv2026/blob/main/LoVe/Lectures/LoVe09_OperationalSemantics_Demo.lean). Open the three Lean copies independently. Execution.pdf accompanies the live worksheet.

| Minutes | In class |
|---|---|
| 0–10 | Reuse the expression environment as a store. Read the five statement constructors and predict the loop’s result from x = 1 and y = 0. |
| 10–30 | Construct the body derivation, then combine the two while rules to certify the whole run. |
| 30–50 | Induct on an execution derivation to prove determinism. Students complete the sequence case. Use right skip as an inversion exercise or homework. |
| 50–60 | Unfold the same loop in one small step. Students choose the next branch and identify the residual command. |

The worksheet supplies the state update and rule declarations. The one-hour stopping point is the first two small steps. Exercise 4.2 chains all seven steps to reach skip in the zero store. Brown continues to the correspondence between the two semantics and parallel execution. The right-skip exercise draws on [LoVe exercise sheet 9](https://github.com/lean-forward/logical_verification_2026/blob/460f6be0846eefc3d9441e4e48d75753fcfe1709/lean/LoVe/LoVe09_OperationalSemantics_ExerciseSheet.lean). The local BSD license accompanies the adaptations.
