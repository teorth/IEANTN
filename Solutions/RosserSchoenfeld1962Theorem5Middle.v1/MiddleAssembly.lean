/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Endpoints01
import Endpoints02
import Endpoints03
import Endpoints04
import Endpoints05
import Endpoints06
import Endpoints07
open Real
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)
namespace RSMiddle
lemma numerical_band {x : ℝ} (hx : 681 ≤ x) (hxu : x ≤ 100000) :
    lowerMain x+2617/10000 < primeReciprocalSum x ∧
    primeReciprocalSum x < upperMain x+2612/10000 := by
  by_cases h708 : x ≤ 708
  · exact interval_bound (by norm_num) hx h708 endpoint_681_708.1 endpoint_681_708.2
  by_cases h738 : x ≤ 738
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h708)) h738 endpoint_708_738.1 endpoint_708_738.2
  by_cases h760 : x ≤ 760
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h738)) h760 endpoint_738_760.1 endpoint_738_760.2
  by_cases h796 : x ≤ 796
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h760)) h796 endpoint_760_796.1 endpoint_760_796.2
  by_cases h826 : x ≤ 826
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h796)) h826 endpoint_796_826.1 endpoint_796_826.2
  by_cases h858 : x ≤ 858
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h826)) h858 endpoint_826_858.1 endpoint_826_858.2
  by_cases h886 : x ≤ 886
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h858)) h886 endpoint_858_886.1 endpoint_858_886.2
  by_cases h928 : x ≤ 928
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h886)) h928 endpoint_886_928.1 endpoint_886_928.2
  by_cases h970 : x ≤ 970
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h928)) h970 endpoint_928_970.1 endpoint_928_970.2
  by_cases h1012 : x ≤ 1012
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h970)) h1012 endpoint_970_1012.1 endpoint_970_1012.2
  by_cases h1050 : x ≤ 1050
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1012)) h1050 endpoint_1012_1050.1 endpoint_1012_1050.2
  by_cases h1090 : x ≤ 1090
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1050)) h1090 endpoint_1050_1090.1 endpoint_1050_1090.2
  by_cases h1122 : x ≤ 1122
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1090)) h1122 endpoint_1090_1122.1 endpoint_1090_1122.2
  by_cases h1170 : x ≤ 1170
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1122)) h1170 endpoint_1122_1170.1 endpoint_1122_1170.2
  by_cases h1222 : x ≤ 1222
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1170)) h1222 endpoint_1170_1222.1 endpoint_1170_1222.2
  by_cases h1278 : x ≤ 1278
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1222)) h1278 endpoint_1222_1278.1 endpoint_1222_1278.2
  by_cases h1318 : x ≤ 1318
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1278)) h1318 endpoint_1278_1318.1 endpoint_1278_1318.2
  by_cases h1380 : x ≤ 1380
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1318)) h1380 endpoint_1318_1380.1 endpoint_1318_1380.2
  by_cases h1450 : x ≤ 1450
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1380)) h1450 endpoint_1380_1450.1 endpoint_1380_1450.2
  by_cases h1510 : x ≤ 1510
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1450)) h1510 endpoint_1450_1510.1 endpoint_1450_1510.2
  by_cases h1570 : x ≤ 1570
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1510)) h1570 endpoint_1510_1570.1 endpoint_1510_1570.2
  by_cases h1618 : x ≤ 1618
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1570)) h1618 endpoint_1570_1618.1 endpoint_1570_1618.2
  by_cases h1668 : x ≤ 1668
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1618)) h1668 endpoint_1618_1668.1 endpoint_1618_1668.2
  by_cases h1732 : x ≤ 1732
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1668)) h1732 endpoint_1668_1732.1 endpoint_1668_1732.2
  by_cases h1800 : x ≤ 1800
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1732)) h1800 endpoint_1732_1800.1 endpoint_1732_1800.2
  by_cases h1876 : x ≤ 1876
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1800)) h1876 endpoint_1800_1876.1 endpoint_1800_1876.2
  by_cases h1972 : x ≤ 1972
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1876)) h1972 endpoint_1876_1972.1 endpoint_1876_1972.2
  by_cases h2062 : x ≤ 2062
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h1972)) h2062 endpoint_1972_2062.1 endpoint_1972_2062.2
  by_cases h2140 : x ≤ 2140
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2062)) h2140 endpoint_2062_2140.1 endpoint_2062_2140.2
  by_cases h2242 : x ≤ 2242
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2140)) h2242 endpoint_2140_2242.1 endpoint_2140_2242.2
  by_cases h2346 : x ≤ 2346
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2242)) h2346 endpoint_2242_2346.1 endpoint_2242_2346.2
  by_cases h2436 : x ≤ 2436
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2346)) h2436 endpoint_2346_2436.1 endpoint_2346_2436.2
  by_cases h2548 : x ≤ 2548
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2436)) h2548 endpoint_2436_2548.1 endpoint_2436_2548.2
  by_cases h2676 : x ≤ 2676
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2548)) h2676 endpoint_2548_2676.1 endpoint_2548_2676.2
  by_cases h2788 : x ≤ 2788
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2676)) h2788 endpoint_2676_2788.1 endpoint_2676_2788.2
  by_cases h2896 : x ≤ 2896
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2788)) h2896 endpoint_2788_2896.1 endpoint_2788_2896.2
  by_cases h3018 : x ≤ 3018
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h2896)) h3018 endpoint_2896_3018.1 endpoint_2896_3018.2
  by_cases h3168 : x ≤ 3168
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h3018)) h3168 endpoint_3018_3168.1 endpoint_3018_3168.2
  by_cases h3322 : x ≤ 3322
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h3168)) h3322 endpoint_3168_3322.1 endpoint_3168_3322.2
  by_cases h3490 : x ≤ 3490
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h3322)) h3490 endpoint_3322_3490.1 endpoint_3322_3490.2
  by_cases h3636 : x ≤ 3636
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h3490)) h3636 endpoint_3490_3636.1 endpoint_3490_3636.2
  by_cases h3792 : x ≤ 3792
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h3636)) h3792 endpoint_3636_3792.1 endpoint_3636_3792.2
  by_cases h3942 : x ≤ 3942
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h3792)) h3942 endpoint_3792_3942.1 endpoint_3792_3942.2
  by_cases h4098 : x ≤ 4098
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h3942)) h4098 endpoint_3942_4098.1 endpoint_3942_4098.2
  by_cases h4260 : x ≤ 4260
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h4098)) h4260 endpoint_4098_4260.1 endpoint_4098_4260.2
  by_cases h4450 : x ≤ 4450
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h4260)) h4450 endpoint_4260_4450.1 endpoint_4260_4450.2
  by_cases h4648 : x ≤ 4648
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h4450)) h4648 endpoint_4450_4648.1 endpoint_4450_4648.2
  by_cases h4870 : x ≤ 4870
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h4648)) h4870 endpoint_4648_4870.1 endpoint_4648_4870.2
  by_cases h5080 : x ≤ 5080
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h4870)) h5080 endpoint_4870_5080.1 endpoint_4870_5080.2
  by_cases h5322 : x ≤ 5322
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h5080)) h5322 endpoint_5080_5322.1 endpoint_5080_5322.2
  by_cases h5562 : x ≤ 5562
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h5322)) h5562 endpoint_5322_5562.1 endpoint_5322_5562.2
  by_cases h5812 : x ≤ 5812
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h5562)) h5812 endpoint_5562_5812.1 endpoint_5562_5812.2
  by_cases h6072 : x ≤ 6072
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h5812)) h6072 endpoint_5812_6072.1 endpoint_5812_6072.2
  by_cases h6322 : x ≤ 6322
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h6072)) h6322 endpoint_6072_6322.1 endpoint_6072_6322.2
  by_cases h6598 : x ≤ 6598
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h6322)) h6598 endpoint_6322_6598.1 endpoint_6322_6598.2
  by_cases h6870 : x ≤ 6870
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h6598)) h6870 endpoint_6598_6870.1 endpoint_6598_6870.2
  by_cases h7176 : x ≤ 7176
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h6870)) h7176 endpoint_6870_7176.1 endpoint_6870_7176.2
  by_cases h7516 : x ≤ 7516
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h7176)) h7516 endpoint_7176_7516.1 endpoint_7176_7516.2
  by_cases h7852 : x ≤ 7852
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h7516)) h7852 endpoint_7516_7852.1 endpoint_7516_7852.2
  by_cases h8218 : x ≤ 8218
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h7852)) h8218 endpoint_7852_8218.1 endpoint_7852_8218.2
  by_cases h8622 : x ≤ 8622
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h8218)) h8622 endpoint_8218_8622.1 endpoint_8218_8622.2
  by_cases h9006 : x ≤ 9006
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h8622)) h9006 endpoint_8622_9006.1 endpoint_8622_9006.2
  by_cases h9396 : x ≤ 9396
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h9006)) h9396 endpoint_9006_9396.1 endpoint_9006_9396.2
  by_cases h9780 : x ≤ 9780
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h9396)) h9780 endpoint_9396_9780.1 endpoint_9396_9780.2
  by_cases h10168 : x ≤ 10168
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h9780)) h10168 endpoint_9780_10168.1 endpoint_9780_10168.2
  by_cases h10600 : x ≤ 10600
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h10168)) h10600 endpoint_10168_10600.1 endpoint_10168_10600.2
  by_cases h11068 : x ≤ 11068
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h10600)) h11068 endpoint_10600_11068.1 endpoint_10600_11068.2
  by_cases h11578 : x ≤ 11578
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h11068)) h11578 endpoint_11068_11578.1 endpoint_11068_11578.2
  by_cases h12106 : x ≤ 12106
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h11578)) h12106 endpoint_11578_12106.1 endpoint_11578_12106.2
  by_cases h12612 : x ≤ 12612
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h12106)) h12612 endpoint_12106_12612.1 endpoint_12106_12612.2
  by_cases h13146 : x ≤ 13146
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h12612)) h13146 endpoint_12612_13146.1 endpoint_12612_13146.2
  by_cases h13708 : x ≤ 13708
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h13146)) h13708 endpoint_13146_13708.1 endpoint_13146_13708.2
  by_cases h14340 : x ≤ 14340
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h13708)) h14340 endpoint_13708_14340.1 endpoint_13708_14340.2
  by_cases h14946 : x ≤ 14946
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h14340)) h14946 endpoint_14340_14946.1 endpoint_14340_14946.2
  by_cases h15558 : x ≤ 15558
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h14946)) h15558 endpoint_14946_15558.1 endpoint_14946_15558.2
  by_cases h16186 : x ≤ 16186
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h15558)) h16186 endpoint_15558_16186.1 endpoint_15558_16186.2
  by_cases h16888 : x ≤ 16888
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h16186)) h16888 endpoint_16186_16888.1 endpoint_16186_16888.2
  by_cases h17580 : x ≤ 17580
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h16888)) h17580 endpoint_16888_17580.1 endpoint_16888_17580.2
  by_cases h18286 : x ≤ 18286
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h17580)) h18286 endpoint_17580_18286.1 endpoint_17580_18286.2
  by_cases h19086 : x ≤ 19086
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h18286)) h19086 endpoint_18286_19086.1 endpoint_18286_19086.2
  by_cases h19936 : x ≤ 19936
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h19086)) h19936 endpoint_19086_19936.1 endpoint_19086_19936.2
  by_cases h20788 : x ≤ 20788
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h19936)) h20788 endpoint_19936_20788.1 endpoint_19936_20788.2
  by_cases h21648 : x ≤ 21648
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h20788)) h21648 endpoint_20788_21648.1 endpoint_20788_21648.2
  by_cases h22542 : x ≤ 22542
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h21648)) h22542 endpoint_21648_22542.1 endpoint_21648_22542.2
  by_cases h23472 : x ≤ 23472
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h22542)) h23472 endpoint_22542_23472.1 endpoint_22542_23472.2
  by_cases h24378 : x ≤ 24378
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h23472)) h24378 endpoint_23472_24378.1 endpoint_23472_24378.2
  by_cases h25390 : x ≤ 25390
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h24378)) h25390 endpoint_24378_25390.1 endpoint_24378_25390.2
  by_cases h26422 : x ≤ 26422
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h25390)) h26422 endpoint_25390_26422.1 endpoint_25390_26422.2
  by_cases h27538 : x ≤ 27538
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h26422)) h27538 endpoint_26422_27538.1 endpoint_26422_27538.2
  by_cases h28656 : x ≤ 28656
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h27538)) h28656 endpoint_27538_28656.1 endpoint_27538_28656.2
  by_cases h29850 : x ≤ 29850
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h28656)) h29850 endpoint_28656_29850.1 endpoint_28656_29850.2
  by_cases h31138 : x ≤ 31138
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h29850)) h31138 endpoint_29850_31138.1 endpoint_29850_31138.2
  by_cases h32440 : x ≤ 32440
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h31138)) h32440 endpoint_31138_32440.1 endpoint_31138_32440.2
  by_cases h33720 : x ≤ 33720
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h32440)) h33720 endpoint_32440_33720.1 endpoint_32440_33720.2
  by_cases h35068 : x ≤ 35068
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h33720)) h35068 endpoint_33720_35068.1 endpoint_33720_35068.2
  by_cases h36522 : x ≤ 36522
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h35068)) h36522 endpoint_35068_36522.1 endpoint_35068_36522.2
  by_cases h37986 : x ≤ 37986
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h36522)) h37986 endpoint_36522_37986.1 endpoint_36522_37986.2
  by_cases h39508 : x ≤ 39508
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h37986)) h39508 endpoint_37986_39508.1 endpoint_37986_39508.2
  by_cases h41148 : x ≤ 41148
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h39508)) h41148 endpoint_39508_41148.1 endpoint_39508_41148.2
  by_cases h42702 : x ≤ 42702
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h41148)) h42702 endpoint_41148_42702.1 endpoint_41148_42702.2
  by_cases h44380 : x ≤ 44380
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h42702)) h44380 endpoint_42702_44380.1 endpoint_42702_44380.2
  by_cases h46180 : x ≤ 46180
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h44380)) h46180 endpoint_44380_46180.1 endpoint_44380_46180.2
  by_cases h48072 : x ≤ 48072
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h46180)) h48072 endpoint_46180_48072.1 endpoint_46180_48072.2
  by_cases h49992 : x ≤ 49992
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h48072)) h49992 endpoint_48072_49992.1 endpoint_48072_49992.2
  by_cases h51948 : x ≤ 51948
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h49992)) h51948 endpoint_49992_51948.1 endpoint_49992_51948.2
  by_cases h54000 : x ≤ 54000
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h51948)) h54000 endpoint_51948_54000.1 endpoint_51948_54000.2
  by_cases h56130 : x ≤ 56130
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h54000)) h56130 endpoint_54000_56130.1 endpoint_54000_56130.2
  by_cases h58216 : x ≤ 58216
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h56130)) h58216 endpoint_56130_58216.1 endpoint_56130_58216.2
  by_cases h60396 : x ≤ 60396
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h58216)) h60396 endpoint_58216_60396.1 endpoint_58216_60396.2
  by_cases h62742 : x ≤ 62742
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h60396)) h62742 endpoint_60396_62742.1 endpoint_60396_62742.2
  by_cases h65202 : x ≤ 65202
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h62742)) h65202 endpoint_62742_65202.1 endpoint_62742_65202.2
  by_cases h67732 : x ≤ 67732
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h65202)) h67732 endpoint_65202_67732.1 endpoint_65202_67732.2
  by_cases h70450 : x ≤ 70450
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h67732)) h70450 endpoint_67732_70450.1 endpoint_67732_70450.2
  by_cases h73140 : x ≤ 73140
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h70450)) h73140 endpoint_70450_73140.1 endpoint_70450_73140.2
  by_cases h75966 : x ≤ 75966
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h73140)) h75966 endpoint_73140_75966.1 endpoint_73140_75966.2
  by_cases h78892 : x ≤ 78892
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h75966)) h78892 endpoint_75966_78892.1 endpoint_75966_78892.2
  by_cases h81898 : x ≤ 81898
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h78892)) h81898 endpoint_78892_81898.1 endpoint_78892_81898.2
  by_cases h85036 : x ≤ 85036
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h81898)) h85036 endpoint_81898_85036.1 endpoint_81898_85036.2
  by_cases h88336 : x ≤ 88336
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h85036)) h88336 endpoint_85036_88336.1 endpoint_85036_88336.2
  by_cases h91752 : x ≤ 91752
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h88336)) h91752 endpoint_88336_91752.1 endpoint_88336_91752.2
  by_cases h95152 : x ≤ 95152
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h91752)) h95152 endpoint_91752_95152.1 endpoint_91752_95152.2
  by_cases h98730 : x ≤ 98730
  · exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h95152)) h98730 endpoint_95152_98730.1 endpoint_95152_98730.2
  exact interval_bound (by norm_num) (le_of_lt (lt_of_not_ge h98730)) hxu endpoint_98730_100000.1 endpoint_98730_100000.2
lemma theorem5_middle (hLo : (2612:ℝ)/10000 < seriesConstant)
    (hHi : seriesConstant < (2617:ℝ)/10000)
    {x : ℝ} (hx : 681 ≤ x) (hxu : x ≤ (10:ℝ)^5) :
    log (log x)+seriesConstant-1/(2*log x^2) < primeReciprocalSum x ∧
    primeReciprocalSum x < log (log x)+seriesConstant+1/(2*log x^2) := by
  have h := numerical_band hx (by norm_num at hxu; exact hxu)
  unfold lowerMain upperMain at h
  constructor <;> linarith [h.1,h.2]
#print axioms theorem5_middle
end RSMiddle
