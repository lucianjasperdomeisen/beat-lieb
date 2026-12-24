module

public import BeatLieb.D4.DatT

/-!
# The table is correct
-/

@[expose] public section

namespace BeatLieb.D4.Dat

open BeatLieb.V2 (Wq pcs chol qZ linZ chn look key cod)

set_option Elab.async false

theorem tb0_ok : V2.cht rpt tb0 = true := by decide +kernel
theorem tb1_ok : V2.cht rpt tb1 = true := by decide +kernel
theorem tb2_ok : V2.cht rpt tb2 = true := by decide +kernel
theorem tb3_ok : V2.cht rpt tb3 = true := by decide +kernel
theorem tb4_ok : V2.cht rpt tb4 = true := by decide +kernel
theorem tb5_ok : V2.cht rpt tb5 = true := by decide +kernel
theorem tb6_ok : V2.cht rpt tb6 = true := by decide +kernel
theorem tb7_ok : V2.cht rpt tb7 = true := by decide +kernel
theorem tb8_ok : V2.cht rpt tb8 = true := by decide +kernel
theorem tb9_ok : V2.cht rpt tb9 = true := by decide +kernel
theorem tb10_ok : V2.cht rpt tb10 = true := by decide +kernel
theorem tb11_ok : V2.cht rpt tb11 = true := by decide +kernel
theorem tb12_ok : V2.cht rpt tb12 = true := by decide +kernel
theorem tb13_ok : V2.cht rpt tb13 = true := by decide +kernel
theorem tb14_ok : V2.cht rpt tb14 = true := by decide +kernel
theorem tb15_ok : V2.cht rpt tb15 = true := by decide +kernel
theorem tn0 : chn rpt 0x1000000000000000000000000005 95 6 [(2, 3)] = true := by decide +kernel
theorem tn1 : chn rpt 0x1000010000000001000000000000000005 76 4 [(0, 4), (3, 3), (1,
    2)] = true := by decide +kernel
theorem tn2 : chn rpt 0x1000000000000000000100000010000000005 81 3 [(3, 4), (0, 2), (1,
    1)] = true := by decide +kernel
theorem tn3 : chn rpt 0x10000000010000000000000000001000000005 18 4 [(4, 4), (3, 3), (0,
    1)] = true := by decide +kernel
theorem tn4 : chn rpt 0x100010000000010000000001000000000000000006 145 6 [(0, 5), (4, 4), (3, 3),
    (1, 2)] = true := by decide +kernel
theorem tn5 : chn rpt 0x10000000100000010000000000000000010000000016 254 0 [(2, 5), (2, 4), (3,
    3), (1, 1), (0, 0)] = true := by decide +kernel
theorem tn6 : chn rpt 0x1000000000000000000000000000100000000000000006 5 4 [(4, 5), (0,
    2)] = true := by decide +kernel
theorem tn7 : chn rpt 0x10000000000000000010000000000100000010000000006 54 2 [(5, 5), (3, 3), (0,
    2), (1, 1)] = true := by decide +kernel
theorem tn8 : chn rpt 0x10000000001000000000010000010000000000000000006 129 8 [(5, 5), (3, 4),
    (0, 3), (2, 2)] = true := by decide +kernel
theorem tn9 : chn rpt 0x10000001000000000000000000000000000000000000000007 277 1 [(0, 6), (1,
    5)] = true := by decide +kernel
theorem tn10 : chn rpt 0x100010000000000010000000000000000000000000000000007 171 4 [(1, 6), (5,
    5), (1, 4)] = true := by decide +kernel
theorem tn11 : chn rpt 0x10000000010000000000000000000000000000000010000000017 314 0 [(3, 6), (2,
    5), (1, 1), (0, 0)] = true := by decide +kernel
theorem tn12 : chn rpt 0x1000000000000000010000000000000000010000000010000000017 271 5 [(5, 6),
    (4, 4), (2, 2), (1, 1), (0, 0)] = true := by decide +kernel
theorem tn13 : chn rpt 0x10000000000000100000000000000010000000000000000000000007 407 2 [(6, 6),
    (0, 5), (0, 3)] = true := by decide +kernel
theorem tn14 : chn rpt 0x10000000001000000000000000000000000001000000000000000007 165 13 [(6, 6),
    (4, 5), (1, 2)] = true := by decide +kernel

/-- **the table is correct** -/
theorem tab_ok : V2.cht rpt tab = true :=
(V2.cht_of tn7 (V2.cht_of tn3 (V2.cht_of tn1 (V2.cht_of tn0 tb0_ok tb1_ok) (V2.cht_of tn2 tb2_ok tb3_ok)) (V2.cht_of tn5 (V2.cht_of tn4 tb4_ok tb5_ok) (V2.cht_of tn6 tb6_ok tb7_ok))) (V2.cht_of tn11 (V2.cht_of tn9 (V2.cht_of tn8 tb8_ok
  tb9_ok) (V2.cht_of tn10 tb10_ok tb11_ok)) (V2.cht_of tn13 (V2.cht_of tn12 tb12_ok tb13_ok) (V2.cht_of tn14 tb14_ok tb15_ok))))

end BeatLieb.D4.Dat
