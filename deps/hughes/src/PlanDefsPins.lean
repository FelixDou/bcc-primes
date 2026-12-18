import Cof2Plan

/-! Statement only. Existential P,W provide a valid singleton-position fixture;
there is no hypothesis in this pin and no validity proof hidden in a definition.
All numerical fixtures have their K, bands and w fixed below. No GridPins.
The numbered comments are the conjunct identifiers in the mutation report. -/

namespace Cof2PlanPins2

open Cof2Plan Finset

def PlanDefsPins : Prop :=
  ∃ P : Count.PositionSet 0, ∃ W : Count.CompanionChoice P,
  -- FIXTURE: the same explicit singleton is used in both finite engines.
  P.points = {Count.e1} ∧
  let X0 : Dirty.Data := ⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩
  let Xb : Dirty.Data := ⟨1, 0, (fun _ => {3, 5}), (fun _ => Real.log 2), 0, P, W⟩
  let Xf : Dirty.Data := ⟨1, 0, (fun _ => {3}), (fun _ => Real.log 2), 0, P, W⟩
  let Xeq : Dirty.Data := ⟨2, 0, (fun i => if i.val = 0 then ∅ else {2}),
    (fun i => if i.val = 0 then (1 : ℝ) / 32 else (1 : ℝ) / 2), 0, P, W⟩
  let Xgap : Dirty.Data := ⟨2, 0, (fun i => if i.val = 0 then ∅ else {2}),
    (fun i => if i.val = 0 then (1 : ℝ) / 30 else (1 : ℝ) / 2), 0, P, W⟩
  -- MU0
  (mu 0 = (0 : ℝ)) ∧
  -- MU1
  (mu 1 = (1 : ℝ)) ∧
  -- MU2
  (mu 2 = (-1 : ℝ)) ∧
  -- MU4
  (mu 4 = (0 : ℝ)) ∧
  -- MU6
  (mu 6 = (1 : ℝ)) ∧
  -- MU30
  (mu 30 = (-1 : ℝ)) ∧
  -- M0_3_-2
  (M0 3 (-2) = 12) ∧
  -- M0_3_2
  (M0 3 (2) = 12) ∧
  -- M0_1_0
  (M0 1 (0) = 0) ∧
  -- M0_0_-2
  (M0 0 (-2) = 0) ∧
  -- M0_1_-1
  (M0 1 (-1) = 2) ∧
  -- PF11
  (Pfr 3 (-2) (6 : ℝ) 5) ∧
  -- PF12
  (¬ (Pfr 3 (-2) (6 : ℝ) 3)) ∧
  -- PF13
  (¬ (Pfr 3 (-2) (6 : ℝ) 25)) ∧
  -- PF14
  (¬ (Pfr 3 (-2) (6 : ℝ) 7)) ∧
  -- PF15
  (Pfr 3 (-2) (5 : ℝ) 5) ∧
  -- PF16
  (¬ (Pfr 3 (-2) (9/2 : ℝ) 5)) ∧
  -- PF17
  (Pfr 3 (-2) (7 : ℝ) 35) ∧
  -- PF18
  (Pfr 3 (-2) (6 : ℝ) 1) ∧
  -- PF19
  (¬ (Pfr 3 (-2) (6 : ℝ) 0)) ∧
  -- PF20
  (Pfr 3 (-2) (-1 : ℝ) 1) ∧
  -- PF21
  (¬ (Pfr 3 (-2) (6 : ℝ) 6)) ∧
  -- CU22
  (cU (2 : ℝ) 12 = Real.log 2+Real.log 3) ∧
  -- CU23
  (cU (5/2 : ℝ) 3 = Real.log 3) ∧
  -- CU24
  (cU (3 : ℝ) 3 = 0) ∧
  -- CU25
  (cU (2 : ℝ) 5 = Real.log 5) ∧
  -- CU26
  (cU (-1 : ℝ) 0 = 0) ∧
  -- CU27
  (cU (-1 : ℝ) 1 = 0) ∧
  -- CU28
  (cU (0 : ℝ) 1 = 0) ∧
  -- CU29
  (cU (0 : ℝ) 4 = 2*Real.log 2) ∧
  -- PP30
  (pp (1 : ℝ) 1 0 = 0) ∧
  -- PP31
  (pp (1 : ℝ) 1 1 = 0) ∧
  -- PP32
  (pp (1 : ℝ) 1 2 = (Real.log 2)) ∧
  -- PP33
  (pp (1 : ℝ) 1 3 = 0) ∧
  -- PP34
  (pp (1 : ℝ) 1 4 = (Real.log 2)) ∧
  -- PP35
  (pp (1 : ℝ) 1 6 = 0) ∧
  -- PP36
  (pp (1 : ℝ) 0 2 = 0) ∧
  -- T137
  (t1 (243 : ℝ) 1 0 = 0) ∧
  -- T138
  (t1 (243 : ℝ) 1 1 = 0) ∧
  -- T139
  (t1 (243 : ℝ) 1 3 = (Real.log 3)) ∧
  -- T140
  (t1 (243 : ℝ) 1 4 = 0) ∧
  -- T141
  (t1 (243 : ℝ) 1 6 = 0) ∧
  -- T142
  (t1 (243 : ℝ) 1 9 = (Real.log 3)) ∧
  -- T143
  (t1 (243 : ℝ) 1 15 = (Real.log 3)) ∧
  -- T144
  (t1 (243 : ℝ) 1 25 = 2*(Real.log 5)) ∧
  -- T145
  (t1 (243 : ℝ) 1 27 = (Real.log 3)) ∧
  -- T146
  (t1 (1 : ℝ) 1 9 = 2*(Real.log 3)) ∧
  -- T147
  (t1 (81 : ℝ) 1 9 = 2*(Real.log 3)) ∧
  -- T248
  (t2 (243 : ℝ) 1 0 = 0) ∧
  -- T249
  (t2 (243 : ℝ) 1 1 = 0) ∧
  -- T250
  (t2 (243 : ℝ) 1 2 = 0) ∧
  -- T251
  (t2 (243 : ℝ) 1 3 = (Real.log 3)) ∧
  -- T252
  (t2 (243 : ℝ) 1 6 = 0) ∧
  -- T253
  (t2 (243 : ℝ) 1 9 = 0) ∧
  -- T254
  (t2 (243 : ℝ) 1 15 = (Real.log 3)) ∧
  -- T255
  (t2 (243 : ℝ) 1 27 = 0) ∧
  -- T256
  (t2 (1 : ℝ) 1 9 = 0) ∧
  -- T257
  (t2 (81 : ℝ) 1 3 = 0) ∧
  -- T258
  (t2 (1025 : ℝ) 1 15 = (Real.log 3)) ∧
  -- T259
  (t2 (16807 : ℝ) 1 105 = -(Real.log 3)-(Real.log 5)-(Real.log 7)) ∧
  -- T360
  (t3 (243 : ℝ) 1 0 = 0) ∧
  -- T361
  (t3 (243 : ℝ) 1 1 = 0) ∧
  -- T362
  (t3 (243 : ℝ) 1 9 = 0) ∧
  -- T363
  (t3 (243 : ℝ) 1 15 = 0) ∧
  -- T364
  (t3 (243 : ℝ) 1 25 = -(Real.log 5)) ∧
  -- T365
  (t3 (1 : ℝ) 1 9 = -(Real.log 3)) ∧
  -- T366
  (t3 (1 : ℝ) 1 6 = 0) ∧
  -- T367
  (t3 (1 : ℝ) 1 15 = -(Real.log 3)-(Real.log 5)) ∧
  -- T368
  (t3 (81 : ℝ) 1 15 = -(Real.log 3)-(Real.log 5)) ∧
  -- ME69
  (muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 3 = (-1 : ℝ)) ∧
  -- ME70
  (muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 5 = (0 : ℝ)) ∧
  -- ME71
  (muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (2 : ℝ) 3 = (0 : ℝ)) ∧
  -- ME72
  (muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 2 = (0 : ℝ)) ∧
  -- ME73
  (muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 9 = (0 : ℝ)) ∧
  -- ME74
  (muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 1 = (1 : ℝ)) ∧
  -- ME75
  (muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 0 = (0 : ℝ)) ∧
  -- ME76
  (muE (((5 : ℝ) / 2) ^ (100 : ℕ)) 1 1 (5 : ℝ) 3 = (0 : ℝ)) ∧
  -- ME77
  (muE (1 : ℝ) 1 1 (5 : ℝ) 1 = (1 : ℝ)) ∧
  -- ME78
  (muE (1 : ℝ) 1 1 (5 : ℝ) 3 = (0 : ℝ)) ∧
  -- W1A79
  (W1a (243 : ℝ) 1 1 1 0 = 0) ∧
  -- W1A80
  (W1a (243 : ℝ) 1 1 1 1 = 1) ∧
  -- W1A81
  (W1a (243 : ℝ) 1 1 1 2 = 0) ∧
  -- W1A82
  (W1a (243 : ℝ) 1 1 1 3 = -1) ∧
  -- W1A83
  (W1a (243 : ℝ) 1 1 1 9 = 0) ∧
  -- W1A84
  (W1a (81 : ℝ) 1 1 1 3 = 0) ∧
  -- W185
  (W1 (243 : ℝ) 1 1 1 0 = 0) ∧
  -- W186
  (W1 (243 : ℝ) 1 1 1 1 = 0) ∧
  -- W187
  (W1 (243 : ℝ) 1 1 1 2 = 0) ∧
  -- W188
  (W1 (243 : ℝ) 1 1 1 3 = (Real.log 3)) ∧
  -- W189
  (W1 (243 : ℝ) 1 1 1 9 = 0) ∧
  -- W190
  (W1 (243 : ℝ) 1 1 1 5 = 0) ∧
  -- W191
  (W1 (81 : ℝ) 1 1 1 3 = 0) ∧
  -- W292
  (W2 (243 : ℝ) 1 1 1 0 = 0) ∧
  -- W293
  (W2 (243 : ℝ) 1 1 1 1 = 0) ∧
  -- W294
  (W2 (243 : ℝ) 1 1 1 2 = 0) ∧
  -- W295
  (W2 (243 : ℝ) 1 1 1 3 = (Real.log 3)) ∧
  -- W296
  (W2 (243 : ℝ) 1 1 1 6 = 0) ∧
  -- W297
  (W2 (243 : ℝ) 1 1 1 9 = -(Real.log 3)) ∧
  -- W298
  (W2 (243 : ℝ) 1 1 1 15 = 0) ∧
  -- W299
  (W2 (81 : ℝ) 1 1 1 3 = 0) ∧
  -- W2100
  (W2 (1025 : ℝ) 1 1 1 15 = 0) ∧
  -- W1AE101
  (W1a ((3 : ℝ) ^ (100 : ℕ)) 0 1 1 3 = (-1 : ℝ)) ∧
  -- W1AE102
  (W1a ((3 : ℝ) ^ (100 : ℕ)) 0 1 1 5 = (0 : ℝ)) ∧
  -- WM103
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (3 : ℝ) 3 = (-3 : ℝ)) ∧
  -- WM104
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 3 = (-15/4 : ℝ)) ∧
  -- WM105
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 5 = (0 : ℝ)) ∧
  -- WM106
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5/2 : ℝ) 3 = (0 : ℝ)) ∧
  -- WM107
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5/2 : ℝ) 1 = (2 : ℝ)) ∧
  -- WM108
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (0 : ℝ) 1 = (1 : ℝ)) ∧
  -- WM109
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 0 = (0 : ℝ)) ∧
  -- WM110
  (Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 1 = (15/4 : ℝ)) ∧
  -- SN111
  (Sn X0 (fun _ => 1) (fun _ => 1) 1 (1) (0 : ℝ) (fun n => (n : ℝ)) = (0 : ℂ)) ∧
  -- SN112
  (Sn X0 (fun _ => 1) (fun _ => 1) 1 (1) (1/2 : ℝ) (fun n => (n : ℝ)) = (1 : ℂ)) ∧
  -- SN113
  (Sn X0 (fun _ => 1) (fun _ => 1) 1 (1) (1 : ℝ) (fun n => (n : ℝ)) = (2 : ℂ)) ∧
  -- SN114
  (Sn X0 (fun _ => 1) (fun _ => 1) 1 (1) (3/2 : ℝ) (fun n => (n : ℝ)) = (5 : ℂ)) ∧
  -- SN115
  (Sn X0 (fun _ => 1) (fun _ => 1) 1 (1) (5/4 : ℝ) (fun n => (n : ℝ)) = (2 : ℂ)) ∧
  -- SN116
  (Sn X0 (fun _ => 1) (fun _ => 1) 1 (1) (4 : ℝ) (fun n => (n : ℝ)) = (26 : ℂ)) ∧
  -- SN117
  (Sn X0 (fun _ => 1) (fun n => if n = 0 then 1 else 0) 1 (-9) (4 : ℝ) (fun _ => 1) = (4 : ℂ)) ∧
  -- SN118
  (Sn X0 (fun _ => 1) (fun n => (n : ℂ) + 1) 2 (-3) (3/2 : ℝ) (fun n => (n : ℝ)) = (16 : ℂ)) ∧
  -- TI119
  (TI X0 (fun _ => 1) (fun _ => 1) 1 (1) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ)) ∧
  -- TI120
  (TI X0 (fun _ => 1) (fun _ => 1) 1 (1) (4 : ℝ) (fun n => (n : ℝ)) (fun y => if y = 1 then 1 else 0) = (12 : ℂ)) ∧
  -- TI121
  (TI X0 (fun _ => 1) (fun _ => 1) 1 (1) (9 : ℝ) (fun _ => 1) (fun y => if y = 3 then 1 else 0) = (0 : ℂ)) ∧
  -- TI122
  (TI X0 (fun _ => 1) (fun _ => 1) 1 (1) ((3 : ℝ) ^ (20 / 9 : ℝ)) (fun _ => 1) (fun y => if y = 3 then 1 else 0) = (2 : ℂ)) ∧
  -- TI123
  (TI X0 (fun _ => 1) (fun n => if n = 0 then 1 else 0) 1 (-9) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ)) ∧
  -- TI124
  (TI X0 (fun _ => 1) (fun n => (n : ℂ) + 1) 2 (1) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (28 : ℂ)) ∧
  -- TI125
  (TI X0 (fun _ => 1) (fun _ => 1) 1 (1) (0 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (0 : ℂ)) ∧
  -- TI126
  (TI X0 (fun _ => 1) (fun _ => 1) 1 (1) (5 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ)) ∧
  -- TI127
  (TI X0 (fun _ => 1) (fun _ => 1) 1 (1) (5/2 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ)) ∧
  -- MT128
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (1) (16 : ℝ) (fun _ => 1) (fun y => if y = 3 then 1 else 0) (3 : ℝ) = (2 : ℂ)) ∧
  -- MT129
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (1) (16 : ℝ) (fun _ => 1) (fun y => if y = 3 then 1 else 0) (5/2 : ℝ) = (5/2 : ℂ)) ∧
  -- MT130
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (2) (64 : ℝ) (fun _ => 1) (fun y => if y = 5 then 1 else 0) (5 : ℝ) = (7 : ℂ)) ∧
  -- MT131
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (1) (4 : ℝ) (fun n => (n : ℝ)) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (12 : ℂ)) ∧
  -- MT132
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (1) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (0 : ℝ) = (0 : ℂ)) ∧
  -- MT133
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (1) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (-1 : ℝ) = (0 : ℂ)) ∧
  -- MT134
  (MT X0 (fun _ => 1) (fun _ => 1) 2 (1) (32 : ℝ) (fun _ => 1) (fun y => if y = 4 then 1 else 0) (4 : ℝ) = (0 : ℂ)) ∧
  -- MT135
  (MT X0 (fun _ => 1) (fun _ => 1) 2 (1) (32 : ℝ) (fun _ => 1) (fun y => if y = 4 then 1 else 0) (3 : ℝ) = (8 : ℂ)) ∧
  -- MT136
  (MT X0 (fun _ => 1) (fun n => (n : ℂ) + 1) 2 (1) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (28 : ℂ)) ∧
  -- MT137
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (1) (5 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (2 : ℂ)) ∧
  -- MT138
  (MT X0 (fun _ => 1) (fun _ => 1) 1 (1) (5/2 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (2 : ℂ)) ∧
  -- BH139
  (BandHyp (Real.log 5 / Real.log 2) 1 (Real.log 2 / Real.log 16) (Real.exp 16) Xb) ∧
  -- BH140
  (¬ (BandHyp (Real.log 5 / Real.log 2) 1 (2 * Real.log 2 / Real.log 16) (Real.exp 16) Xb)) ∧
  -- BH141
  (¬ (BandHyp (Real.log 5 / Real.log 2) 1 0 (Real.exp 1) Xb)) ∧
  -- BH142
  (BandHyp (Real.log ((9 : ℝ) / 2) / Real.log 2) 1 0 (Real.exp 16) Xf) ∧
  -- BH143
  (BandHyp 2 1 0 (Real.exp 1) Xeq) ∧
  -- BH144
  (¬ (BandHyp 2 1 0 (Real.exp 1) Xgap))

end Cof2PlanPins2
