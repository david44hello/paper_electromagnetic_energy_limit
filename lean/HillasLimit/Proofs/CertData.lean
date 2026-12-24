-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.CertCell

/-!
# The data of the bound for the constant

Each cell covers the numbers `β` with `D₁/20 ≤ β/(1+β) ≤ D₂/20`. The test polynomials were found by
numerical optimization. How they were found does not matter for the proof. Only the checks below
matter, and they are done with integers.
-/

@[expose] public section

namespace HillasLimit.Cert

/-- Test functions for `0/20 ≤ β/(1+β) ≤ 2/20`. -/
def cell₁ : Cell where
  N := 10000000
  m := 1000
  stop := 895
  A₁ := 20
  D₁ := 0
  A₂ := 18
  D₂ := 2
  k₁ := [1998928, -999271, -1861, 1373]
  k₂ := [1985570, -1088564, -26833, 19376]

theorem cell₁_valid : cell₁.Valid 1012 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[447], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[223, 447, 671, 783], by decide +kernel⟩
  P₁ := ⟨[447], by decide +kernel⟩
  P₂ := ⟨[447, 671], by decide +kernel⟩
  P₃ := ⟨[447], by decide +kernel⟩
  P₄ := ⟨[447], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `2/20 ≤ β/(1+β) ≤ 4/20`. -/
def cell₂ : Cell where
  N := 10000000
  m := 1000
  stop := 814
  A₁ := 18
  D₁ := 2
  A₂ := 16
  D₂ := 4
  k₁ := [1999050, -1099941, 21, -244]
  k₂ := [1988541, -1198961, 778, -2757]

theorem cell₂_valid : cell₂.Valid 1012 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[], by decide +kernel⟩
  P₁ := ⟨[], by decide +kernel⟩
  P₂ := ⟨[], by decide +kernel⟩
  P₃ := ⟨[], by decide +kernel⟩
  P₄ := ⟨[], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `4/20 ≤ β/(1+β) ≤ 6/20`. -/
def cell₃ : Cell where
  N := 10000000
  m := 1000
  stop := 751
  A₁ := 16
  D₁ := 4
  A₂ := 14
  D₂ := 6
  k₁ := [1998321, -1200105, 1331, -3106]
  k₂ := [1990411, -1299959, 6725, -13700]

theorem cell₃_valid : cell₃.Valid 1012 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[375], by decide +kernel⟩
  P₁ := ⟨[375], by decide +kernel⟩
  P₂ := ⟨[375], by decide +kernel⟩
  P₃ := ⟨[375], by decide +kernel⟩
  P₄ := ⟨[375], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `6/20 ≤ β/(1+β) ≤ 8/20`. -/
def cell₄ : Cell where
  N := 10000000
  m := 1000
  stop := 695
  A₁ := 14
  D₁ := 6
  A₂ := 12
  D₂ := 8
  k₁ := [1999396, -1301943, 8649, -15004]
  k₂ := [1994128, -1406828, 32933, -49825]

theorem cell₄_valid : cell₄.Valid 1012 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[173, 347], by decide +kernel⟩
  P₁ := ⟨[173, 347], by decide +kernel⟩
  P₂ := ⟨[173, 347], by decide +kernel⟩
  P₃ := ⟨[173, 347], by decide +kernel⟩
  P₄ := ⟨[173, 347], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `8/20 ≤ β/(1+β) ≤ 9/20`. -/
def cell₅ : Cell where
  N := 10000000
  m := 1000
  stop := 661
  A₁ := 12
  D₁ := 8
  A₂ := 11
  D₂ := 9
  k₁ := [1998175, -1406069, 28046, -45749]
  k₂ := [1997174, -1461746, 52812, -79819]

theorem cell₅_valid : cell₅.Valid 1012 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[165, 330], by decide +kernel⟩
  P₁ := ⟨[165, 330], by decide +kernel⟩
  P₂ := ⟨[165, 330], by decide +kernel⟩
  P₃ := ⟨[165, 330], by decide +kernel⟩
  P₄ := ⟨[165, 330], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `9/20 ≤ β/(1+β) ≤ 10/20`. -/
def cell₆ : Cell where
  N := 10000000
  m := 1000
  stop := 644
  A₁ := 11
  D₁ := 9
  A₂ := 10
  D₂ := 10
  k₁ := [1999139, -1460550, 47147, -74504]
  k₂ := [1999939, -1520226, 86847, -127326]

theorem cell₆_valid : cell₆.Valid 1012 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[80, 161, 322, 483], by decide +kernel⟩
  P₁ := ⟨[80, 161, 241, 322, 483], by decide +kernel⟩
  P₂ := ⟨[80, 161, 241, 322, 402, 483], by decide +kernel⟩
  P₃ := ⟨[80, 161, 241, 322, 402, 483], by decide +kernel⟩
  P₄ := ⟨[80, 161, 241, 281, 322, 342, 362, 402, 483], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `10/20 ≤ β/(1+β) ≤ 12/20`. -/
def cell₇ : Cell where
  N := 10000000
  m := 1000
  stop := 585
  A₁ := 10
  D₁ := 10
  A₂ := 8
  D₂ := 12
  k₁ := [1957318, -1502333, 62718, -108709]
  k₂ := [1955786, -1627772, 191610, -291443]

theorem cell₇_valid : cell₇.Valid 1057 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[292], by decide +kernel⟩
  P₁ := ⟨[292], by decide +kernel⟩
  P₂ := ⟨[292], by decide +kernel⟩
  P₃ := ⟨[292], by decide +kernel⟩
  P₄ := ⟨[146, 292], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `12/20 ≤ β/(1+β) ≤ 14/20`. -/
def cell₈ : Cell where
  N := 10000000
  m := 1000
  stop := 538
  A₁ := 8
  D₁ := 12
  A₂ := 6
  D₂ := 14
  k₁ := [1965381, -1613525, 122686, -216733]
  k₂ := [1964709, -1761152, 364559, -567115]

theorem cell₈_valid : cell₈.Valid 1057 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[269], by decide +kernel⟩
  P₁ := ⟨[134, 269], by decide +kernel⟩
  P₂ := ⟨[134, 269], by decide +kernel⟩
  P₃ := ⟨[134, 269], by decide +kernel⟩
  P₄ := ⟨[134, 269], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `14/20 ≤ β/(1+β) ≤ 16/20`. -/
def cell₉ : Cell where
  N := 10000000
  m := 1000
  stop := 495
  A₁ := 6
  D₁ := 14
  A₂ := 4
  D₂ := 16
  k₁ := [1975940, -1729446, 209735, -387359]
  k₂ := [1976147, -1913747, 649503, -1040272]

theorem cell₉_valid : cell₉.Valid 1057 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[123, 247], by decide +kernel⟩
  P₁ := ⟨[123, 247], by decide +kernel⟩
  P₂ := ⟨[123, 247], by decide +kernel⟩
  P₃ := ⟨[123, 247], by decide +kernel⟩
  P₄ := ⟨[123, 247], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `16/20 ≤ β/(1+β) ≤ 18/20`. -/
def cell₁₀ : Cell where
  N := 10000000
  m := 1000
  stop := 452
  A₁ := 4
  D₁ := 16
  A₂ := 2
  D₂ := 18
  k₁ := [1991479, -1851426, 326222, -632987]
  k₂ := [1990130, -2062400, 957614, -1645404]

theorem cell₁₀_valid : cell₁₀.Valid 1057 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[113, 226], by decide +kernel⟩
  P₁ := ⟨[113, 226], by decide +kernel⟩
  P₂ := ⟨[113, 226, 339], by decide +kernel⟩
  P₃ := ⟨[113, 226, 339], by decide +kernel⟩
  P₄ := ⟨[113, 226, 339], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `18/20 ≤ β/(1+β) ≤ 19/20`. -/
def cell₁₁ : Cell where
  N := 10000000
  m := 1000
  stop := 431
  A₁ := 2
  D₁ := 18
  A₂ := 1
  D₂ := 19
  k₁ := [1996857, -2003889, 640213, -1209142]
  k₂ := [1998157, -2131460, 1096106, -1966324]

theorem cell₁₁_valid : cell₁₁.Valid 1057 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[], by decide +kernel⟩
  X₁ := ⟨[], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[53, 107, 161, 215, 269, 323], by decide +kernel⟩
  P₁ := ⟨[53, 107, 161, 215, 269, 323], by decide +kernel⟩
  P₂ := ⟨[53, 107, 161, 215, 269, 323], by decide +kernel⟩
  P₃ := ⟨[53, 107, 161, 215, 242, 269, 323], by decide +kernel⟩
  P₄ := ⟨[53, 107, 161, 215, 242, 269, 323], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

/-- Test functions for `19/20 ≤ β/(1+β) ≤ 20/20`. -/
def cell₁₂ : Cell where
  N := 10000000000
  m := 10000
  stop := 4173
  A₁ := 1
  D₁ := 19
  A₂ := 0
  D₂ := 20
  k₁ := [1999141107, -1935669362, -709705310, 19502337725, -328204044738, 3552186999791,
    -25907697247038, 129749977005297, -447236780706549, 1042944739662033, -1572175239859606,
    1383133831145782, -539674709177876]
  k₂ := [1996811041, -1667280358, -17248243069, 483960164549, -8195546299053, 89532929400881,
    -656888562104046, 3301467198989409, -11393685967443162, 26543564521143320, -39884460932389200,
    34894780778305544, -13504133968198548]

theorem cell₁₂_valid : cell₁₂.Valid 1057 1000 where
  N_pos := by decide
  m_pos := by decide
  num_pos := by decide
  den_pos := by decide
  stop_nonneg := by decide
  stop_lt := by decide
  X₀ := ⟨[2086], by decide +kernel⟩
  X₁ := ⟨[1043, 2086], by decide +kernel⟩
  X₂ := ⟨[], by decide +kernel⟩
  P₀ := ⟨[260, 521, 1043, 1564, 2086, 3129, 3651], by decide +kernel⟩
  P₁ := ⟨[65, 130, 260, 521, 1043, 1564, 2086, 2607, 3129, 3651], by decide +kernel⟩
  P₂ := ⟨[32, 65, 130, 260, 390, 521, 782, 1043, 1303, 1564, 2086, 2607, 3129, 3651],
    by decide +kernel⟩
  P₃ := ⟨[32, 65, 97, 130, 260, 390, 521, 651, 782, 1043, 1303, 1564, 2086, 2346, 2607, 3129,
    3651, 3912], by decide +kernel⟩
  P₄ := ⟨[32, 65, 81, 97, 113, 130, 162, 195, 260, 390, 521, 586, 651, 782, 1043, 1303, 1433,
    1498, 1564, 1825, 2086, 2216, 2346, 2476, 2607, 2868, 3129, 3259, 3324, 3390, 3651, 3781,
    3846, 3879, 3912], by decide +kernel⟩
  F₀ := by decide +kernel
  F₁ := by decide +kernel
  F₂ := by decide +kernel

end HillasLimit.Cert
