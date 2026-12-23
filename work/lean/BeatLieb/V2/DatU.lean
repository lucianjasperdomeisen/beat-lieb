module

public import BeatLieb.V2.DatT

/-!
# The table is correct
-/

@[expose] public section

namespace BeatLieb.V2

set_option Elab.async false

theorem tb0_ok : cht rpt tb0 = true := by decide +kernel
theorem tb1_ok : cht rpt tb1 = true := by decide +kernel
theorem tb2_ok : cht rpt tb2 = true := by decide +kernel
theorem tb3_ok : cht rpt tb3 = true := by decide +kernel
theorem tb4_ok : cht rpt tb4 = true := by decide +kernel
theorem tb5_ok : cht rpt tb5 = true := by decide +kernel
theorem tb6_ok : cht rpt tb6 = true := by decide +kernel
theorem tb7_ok : cht rpt tb7 = true := by decide +kernel
theorem tb8_ok : cht rpt tb8 = true := by decide +kernel
theorem tb9_ok : cht rpt tb9 = true := by decide +kernel
theorem tb10_ok : cht rpt tb10 = true := by decide +kernel
theorem tb11_ok : cht rpt tb11 = true := by decide +kernel
theorem tb12_ok : cht rpt tb12 = true := by decide +kernel
theorem tb13_ok : cht rpt tb13 = true := by decide +kernel
theorem tb14_ok : cht rpt tb14 = true := by decide +kernel
theorem tb15_ok : cht rpt tb15 = true := by decide +kernel
theorem tn0 : chn rpt 0x100000010000000000000000001000000006 12 7 [(2, 4), (3, 3), (0,
    1)] = true := by decide +kernel
theorem tn1 : chn rpt 0x1000000000000000000000000100000000000000007 34 5 [(1, 5), (0,
    2)] = true := by decide +kernel
theorem tn2 : chn rpt 0x100000010000000000000000000000000001000000006 12 4 [(3, 5), (4, 4), (0,
    1)] = true := by decide +kernel
theorem tn3 : chn rpt 0x10000000000020000000000000000000000000000000017 1440 0 [(5, 5), (1, 4),
    (1, 4), (0, 0)] = true := by decide +kernel
theorem tn4 : chn rpt 0x10010000000010000000010000000000100000010000000007 1109 8 [(0, 6), (5,
    5), (4, 4), (3, 3), (0, 2), (1, 1)] = true := by decide +kernel
theorem tn5 : chn rpt 0x1000010000000000000000000000000001000000000000000018 1143 0 [(2, 6), (5,
    5), (1, 2), (0, 0)] = true := by decide +kernel
theorem tn6 : chn rpt 0x100000000000000000000000010000000000000000000000000008 855 10 [(4, 6),
    (3, 3)] = true := by decide +kernel
theorem tn7 : chn rpt 0x1000010000000000000000000000000000010000000000000000007 322 5 [(5, 6),
    (0, 6), (2, 2)] = true := by decide +kernel
theorem tn8 : chn rpt 0x10000000000010000010000000010000000000000000000000000017 125 1 [(6, 6),
    (2, 5), (4, 4), (3, 3), (0, 0)] = true := by decide +kernel
theorem tn9 : chn rpt 0x1000000000010000000000001000000000000000000000010000000008 1225 3 [(0,
    7), (5, 5), (0, 4), (1, 1)] = true := by decide +kernel
theorem tn10 : chn rpt 0x100000000000000000000000001000000010000000000000000000000008 512 0 [(2,
    7), (0, 4), (0, 3)] = true := by decide +kernel
theorem tn11 : chn rpt 0x1000010000000000100000010000000000000000000000000000000000018 1254 13 [(3, 7), (6, 6), (3, 5), (4, 4), (0, 0)] = true := by decide +kernel
theorem tn12 : chn rpt 0x100000000000000001000000000000000000000000001000000000000000008 582 11 [(5, 7), (4, 5), (1, 2)] = true := by decide +kernel
theorem tn13 : chn rpt 0x10000000000000000000000100010000000000010000000000000010000000008 1755 2 [(7, 7), (0, 5), (4, 4), (0, 3), (1, 1)] = true := by decide +kernel
theorem tn14 : chn rpt 0x10000000000010000001000000000000000000000000000000000000000000008 726 15 [(7, 7), (3, 6), (4, 5)] = true := by decide +kernel

/-- **the table is correct** -/
theorem tab_ok : cht rpt tab = true :=
(cht_of tn7 (cht_of tn3 (cht_of tn1 (cht_of tn0 tb0_ok tb1_ok) (cht_of tn2 tb2_ok tb3_ok)) (cht_of tn5 (cht_of tn4 tb4_ok tb5_ok) (cht_of tn6 tb6_ok tb7_ok))) (cht_of tn11 (cht_of tn9 (cht_of tn8 tb8_ok tb9_ok) (cht_of tn10 tb10_ok
  tb11_ok)) (cht_of tn13 (cht_of tn12 tb12_ok tb13_ok) (cht_of tn14 tb14_ok tb15_ok))))

end BeatLieb.V2
