import OMAReductions.R_mse_2410720_R1
import Mathlib

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mse_2410720_R1.H1 := by
  intro n hgt hev hhi
  obtain ⟨m, hm⟩ := hev
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 200 := by omega
  by_cases h_2_200 : m ≤ 101
  ·
    by_cases h_2_101 : m ≤ 51
    ·
      by_cases h_2_51 : m ≤ 26
      ·
        by_cases h_2_26 : m ≤ 14
        ·
          by_cases h_2_14 : m ≤ 8
          ·
            by_cases h_2_8 : m ≤ 5
            ·
              by_cases h_2_5 : m ≤ 3
              ·
                by_cases h_2_3 : m ≤ 2
                ·
                  have h_eq : m = 2 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 3 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                by_cases h_4_5 : m ≤ 4
                ·
                  have h_eq : m = 4 := by omega
                  subst h_eq
                  exact ⟨3, 5, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 5 := by omega
                  subst h_eq
                  exact ⟨1, 9, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_6_8 : m ≤ 7
              ·
                by_cases h_6_7 : m ≤ 6
                ·
                  have h_eq : m = 6 := by omega
                  subst h_eq
                  exact ⟨1, 11, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 7 := by omega
                  subst h_eq
                  exact ⟨5, 9, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 8 := by omega
                subst h_eq
                exact ⟨1, 15, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_9_14 : m ≤ 11
            ·
              by_cases h_9_11 : m ≤ 10
              ·
                by_cases h_9_10 : m ≤ 9
                ·
                  have h_eq : m = 9 := by omega
                  subst h_eq
                  exact ⟨5, 13, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 10 := by omega
                  subst h_eq
                  exact ⟨1, 19, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 11 := by omega
                subst h_eq
                exact ⟨5, 17, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_12_14 : m ≤ 13
              ·
                by_cases h_12_13 : m ≤ 12
                ·
                  have h_eq : m = 12 := by omega
                  subst h_eq
                  exact ⟨5, 19, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 13 := by omega
                  subst h_eq
                  exact ⟨1, 25, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 14 := by omega
                subst h_eq
                exact ⟨3, 25, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_15_26 : m ≤ 20
          ·
            by_cases h_15_20 : m ≤ 17
            ·
              by_cases h_15_17 : m ≤ 16
              ·
                by_cases h_15_16 : m ≤ 15
                ·
                  have h_eq : m = 15 := by omega
                  subst h_eq
                  exact ⟨1, 29, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 16 := by omega
                  subst h_eq
                  exact ⟨7, 25, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 17 := by omega
                subst h_eq
                exact ⟨5, 29, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_18_20 : m ≤ 19
              ·
                by_cases h_18_19 : m ≤ 18
                ·
                  have h_eq : m = 18 := by omega
                  subst h_eq
                  exact ⟨1, 35, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 19 := by omega
                  subst h_eq
                  exact ⟨3, 35, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 20 := by omega
                subst h_eq
                exact ⟨1, 39, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_21_26 : m ≤ 23
            ·
              by_cases h_21_23 : m ≤ 22
              ·
                by_cases h_21_22 : m ≤ 21
                ·
                  have h_eq : m = 21 := by omega
                  subst h_eq
                  exact ⟨11, 31, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 22 := by omega
                  subst h_eq
                  exact ⟨5, 39, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 23 := by omega
                subst h_eq
                exact ⟨1, 45, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_24_26 : m ≤ 25
              ·
                by_cases h_24_25 : m ≤ 24
                ·
                  have h_eq : m = 24 := by omega
                  subst h_eq
                  exact ⟨5, 43, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 25 := by omega
                  subst h_eq
                  exact ⟨1, 49, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 26 := by omega
                subst h_eq
                exact ⟨1, 51, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
      ·
        by_cases h_27_51 : m ≤ 39
        ·
          by_cases h_27_39 : m ≤ 33
          ·
            by_cases h_27_33 : m ≤ 30
            ·
              by_cases h_27_30 : m ≤ 28
              ·
                by_cases h_27_28 : m ≤ 27
                ·
                  have h_eq : m = 27 := by omega
                  subst h_eq
                  exact ⟨5, 49, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 28 := by omega
                  subst h_eq
                  exact ⟨3, 53, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                by_cases h_29_30 : m ≤ 29
                ·
                  have h_eq : m = 29 := by omega
                  subst h_eq
                  exact ⟨13, 45, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 30 := by omega
                  subst h_eq
                  exact ⟨1, 59, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_31_33 : m ≤ 32
              ·
                by_cases h_31_32 : m ≤ 31
                ·
                  have h_eq : m = 31 := by omega
                  subst h_eq
                  exact ⟨1, 61, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 32 := by omega
                  subst h_eq
                  exact ⟨5, 59, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 33 := by omega
                subst h_eq
                exact ⟨1, 65, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_34_39 : m ≤ 36
            ·
              by_cases h_34_36 : m ≤ 35
              ·
                by_cases h_34_35 : m ≤ 34
                ·
                  have h_eq : m = 34 := by omega
                  subst h_eq
                  exact ⟨5, 63, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 35 := by omega
                  subst h_eq
                  exact ⟨1, 69, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 36 := by omega
                subst h_eq
                exact ⟨1, 71, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_37_39 : m ≤ 38
              ·
                by_cases h_37_38 : m ≤ 37
                ·
                  have h_eq : m = 37 := by omega
                  subst h_eq
                  exact ⟨5, 69, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 38 := by omega
                  subst h_eq
                  exact ⟨13, 63, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 39 := by omega
                subst h_eq
                exact ⟨5, 73, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_40_51 : m ≤ 45
          ·
            by_cases h_40_45 : m ≤ 42
            ·
              by_cases h_40_42 : m ≤ 41
              ·
                by_cases h_40_41 : m ≤ 40
                ·
                  have h_eq : m = 40 := by omega
                  subst h_eq
                  exact ⟨1, 79, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 41 := by omega
                  subst h_eq
                  exact ⟨7, 75, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 42 := by omega
                subst h_eq
                exact ⟨17, 67, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_43_45 : m ≤ 44
              ·
                by_cases h_43_44 : m ≤ 43
                ·
                  have h_eq : m = 43 := by omega
                  subst h_eq
                  exact ⟨1, 85, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 44 := by omega
                  subst h_eq
                  exact ⟨3, 85, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 45 := by omega
                subst h_eq
                exact ⟨7, 83, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_46_51 : m ≤ 48
            ·
              by_cases h_46_48 : m ≤ 47
              ·
                by_cases h_46_47 : m ≤ 46
                ·
                  have h_eq : m = 46 := by omega
                  subst h_eq
                  exact ⟨5, 87, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 47 := by omega
                  subst h_eq
                  exact ⟨17, 77, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 48 := by omega
                subst h_eq
                exact ⟨1, 95, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_49_51 : m ≤ 50
              ·
                by_cases h_49_50 : m ≤ 49
                ·
                  have h_eq : m = 49 := by omega
                  subst h_eq
                  exact ⟨3, 95, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 50 := by omega
                  subst h_eq
                  exact ⟨7, 93, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 51 := by omega
                subst h_eq
                exact ⟨1, 101, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
    ·
      by_cases h_52_101 : m ≤ 76
      ·
        by_cases h_52_76 : m ≤ 64
        ·
          by_cases h_52_64 : m ≤ 58
          ·
            by_cases h_52_58 : m ≤ 55
            ·
              by_cases h_52_55 : m ≤ 53
              ·
                by_cases h_52_53 : m ≤ 52
                ·
                  have h_eq : m = 52 := by omega
                  subst h_eq
                  exact ⟨7, 97, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 53 := by omega
                  subst h_eq
                  exact ⟨3, 103, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                by_cases h_54_55 : m ≤ 54
                ·
                  have h_eq : m = 54 := by omega
                  subst h_eq
                  exact ⟨13, 95, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 55 := by omega
                  subst h_eq
                  exact ⟨13, 97, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_56_58 : m ≤ 57
              ·
                by_cases h_56_57 : m ≤ 56
                ·
                  have h_eq : m = 56 := by omega
                  subst h_eq
                  exact ⟨5, 107, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 57 := by omega
                  subst h_eq
                  exact ⟨5, 109, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 58 := by omega
                subst h_eq
                exact ⟨3, 113, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_59_64 : m ≤ 61
            ·
              by_cases h_59_61 : m ≤ 60
              ·
                by_cases h_59_60 : m ≤ 59
                ·
                  have h_eq : m = 59 := by omega
                  subst h_eq
                  exact ⟨5, 113, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 60 := by omega
                  subst h_eq
                  exact ⟨17, 103, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 61 := by omega
                subst h_eq
                exact ⟨1, 121, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_62_64 : m ≤ 63
              ·
                by_cases h_62_63 : m ≤ 62
                ·
                  have h_eq : m = 62 := by omega
                  subst h_eq
                  exact ⟨7, 117, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 63 := by omega
                  subst h_eq
                  exact ⟨5, 121, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 64 := by omega
                subst h_eq
                exact ⟨3, 125, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_65_76 : m ≤ 70
          ·
            by_cases h_65_70 : m ≤ 67
            ·
              by_cases h_65_67 : m ≤ 66
              ·
                by_cases h_65_66 : m ≤ 65
                ·
                  have h_eq : m = 65 := by omega
                  subst h_eq
                  exact ⟨3, 127, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 66 := by omega
                  subst h_eq
                  exact ⟨1, 131, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 67 := by omega
                subst h_eq
                exact ⟨7, 127, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_68_70 : m ≤ 69
              ·
                by_cases h_68_69 : m ≤ 68
                ·
                  have h_eq : m = 68 := by omega
                  subst h_eq
                  exact ⟨3, 133, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 69 := by omega
                  subst h_eq
                  exact ⟨29, 109, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 70 := by omega
                subst h_eq
                exact ⟨1, 139, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_71_76 : m ≤ 73
            ·
              by_cases h_71_73 : m ≤ 72
              ·
                by_cases h_71_72 : m ≤ 71
                ·
                  have h_eq : m = 71 := by omega
                  subst h_eq
                  exact ⟨1, 141, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 72 := by omega
                  subst h_eq
                  exact ⟨17, 127, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 73 := by omega
                subst h_eq
                exact ⟨1, 145, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_74_76 : m ≤ 75
              ·
                by_cases h_74_75 : m ≤ 74
                ·
                  have h_eq : m = 74 := by omega
                  subst h_eq
                  exact ⟨19, 129, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 75 := by omega
                  subst h_eq
                  exact ⟨11, 139, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 76 := by omega
                subst h_eq
                exact ⟨15, 137, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
      ·
        by_cases h_77_101 : m ≤ 89
        ·
          by_cases h_77_89 : m ≤ 83
          ·
            by_cases h_77_83 : m ≤ 80
            ·
              by_cases h_77_80 : m ≤ 78
              ·
                by_cases h_77_78 : m ≤ 77
                ·
                  have h_eq : m = 77 := by omega
                  subst h_eq
                  exact ⟨5, 149, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 78 := by omega
                  subst h_eq
                  exact ⟨23, 133, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                by_cases h_79_80 : m ≤ 79
                ·
                  have h_eq : m = 79 := by omega
                  subst h_eq
                  exact ⟨5, 153, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 80 := by omega
                  subst h_eq
                  exact ⟨1, 159, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_81_83 : m ≤ 82
              ·
                by_cases h_81_82 : m ≤ 81
                ·
                  have h_eq : m = 81 := by omega
                  subst h_eq
                  exact ⟨7, 155, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 82 := by omega
                  subst h_eq
                  exact ⟨5, 159, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 83 := by omega
                subst h_eq
                exact ⟨1, 165, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_84_89 : m ≤ 86
            ·
              by_cases h_84_86 : m ≤ 85
              ·
                by_cases h_84_85 : m ≤ 84
                ·
                  have h_eq : m = 84 := by omega
                  subst h_eq
                  exact ⟨5, 163, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 85 := by omega
                  subst h_eq
                  exact ⟨1, 169, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 86 := by omega
                subst h_eq
                exact ⟨1, 171, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_87_89 : m ≤ 88
              ·
                by_cases h_87_88 : m ≤ 87
                ·
                  have h_eq : m = 87 := by omega
                  subst h_eq
                  exact ⟨5, 169, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 88 := by omega
                  subst h_eq
                  exact ⟨1, 175, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 89 := by omega
                subst h_eq
                exact ⟨9, 169, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_90_101 : m ≤ 95
          ·
            by_cases h_90_95 : m ≤ 92
            ·
              by_cases h_90_92 : m ≤ 91
              ·
                by_cases h_90_91 : m ≤ 90
                ·
                  have h_eq : m = 90 := by omega
                  subst h_eq
                  exact ⟨11, 169, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 91 := by omega
                  subst h_eq
                  exact ⟨1, 181, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 92 := by omega
                subst h_eq
                exact ⟨5, 179, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_93_95 : m ≤ 94
              ·
                by_cases h_93_94 : m ≤ 93
                ·
                  have h_eq : m = 93 := by omega
                  subst h_eq
                  exact ⟨11, 175, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 94 := by omega
                  subst h_eq
                  exact ⟨3, 185, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 95 := by omega
                subst h_eq
                exact ⟨3, 187, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_96_101 : m ≤ 98
            ·
              by_cases h_96_98 : m ≤ 97
              ·
                by_cases h_96_97 : m ≤ 96
                ·
                  have h_eq : m = 96 := by omega
                  subst h_eq
                  exact ⟨5, 187, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 97 := by omega
                  subst h_eq
                  exact ⟨7, 187, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 98 := by omega
                subst h_eq
                exact ⟨1, 195, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_99_101 : m ≤ 100
              ·
                by_cases h_99_100 : m ≤ 99
                ·
                  have h_eq : m = 99 := by omega
                  subst h_eq
                  exact ⟨5, 193, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 100 := by omega
                  subst h_eq
                  exact ⟨1, 199, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 101 := by omega
                subst h_eq
                exact ⟨1, 201, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
  ·
    by_cases h_102_200 : m ≤ 151
    ·
      by_cases h_102_151 : m ≤ 126
      ·
        by_cases h_102_126 : m ≤ 114
        ·
          by_cases h_102_114 : m ≤ 108
          ·
            by_cases h_102_108 : m ≤ 105
            ·
              by_cases h_102_105 : m ≤ 103
              ·
                by_cases h_102_103 : m ≤ 102
                ·
                  have h_eq : m = 102 := by omega
                  subst h_eq
                  exact ⟨5, 199, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 103 := by omega
                  subst h_eq
                  exact ⟨1, 205, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                by_cases h_104_105 : m ≤ 104
                ·
                  have h_eq : m = 104 := by omega
                  subst h_eq
                  exact ⟨3, 205, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 105 := by omega
                  subst h_eq
                  exact ⟨1, 209, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_106_108 : m ≤ 107
              ·
                by_cases h_106_107 : m ≤ 106
                ·
                  have h_eq : m = 106 := by omega
                  subst h_eq
                  exact ⟨11, 201, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 107 := by omega
                  subst h_eq
                  exact ⟨15, 199, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 108 := by omega
                subst h_eq
                exact ⟨5, 211, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_109_114 : m ≤ 111
            ·
              by_cases h_109_111 : m ≤ 110
              ·
                by_cases h_109_110 : m ≤ 109
                ·
                  have h_eq : m = 109 := by omega
                  subst h_eq
                  exact ⟨3, 215, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 110 := by omega
                  subst h_eq
                  exact ⟨1, 219, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 111 := by omega
                subst h_eq
                exact ⟨1, 221, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_112_114 : m ≤ 113
              ·
                by_cases h_112_113 : m ≤ 112
                ·
                  have h_eq : m = 112 := by omega
                  subst h_eq
                  exact ⟨5, 219, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 113 := by omega
                  subst h_eq
                  exact ⟨11, 215, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 114 := by omega
                subst h_eq
                exact ⟨5, 223, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_115_126 : m ≤ 120
          ·
            by_cases h_115_120 : m ≤ 117
            ·
              by_cases h_115_117 : m ≤ 116
              ·
                by_cases h_115_116 : m ≤ 115
                ·
                  have h_eq : m = 115 := by omega
                  subst h_eq
                  exact ⟨7, 223, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 116 := by omega
                  subst h_eq
                  exact ⟨1, 231, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 117 := by omega
                subst h_eq
                exact ⟨17, 217, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_118_120 : m ≤ 119
              ·
                by_cases h_118_119 : m ≤ 118
                ·
                  have h_eq : m = 118 := by omega
                  subst h_eq
                  exact ⟨5, 231, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 119 := by omega
                  subst h_eq
                  exact ⟨3, 235, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 120 := by omega
                subst h_eq
                exact ⟨13, 227, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_121_126 : m ≤ 123
            ·
              by_cases h_121_123 : m ≤ 122
              ·
                by_cases h_121_122 : m ≤ 121
                ·
                  have h_eq : m = 121 := by omega
                  subst h_eq
                  exact ⟨5, 237, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 122 := by omega
                  subst h_eq
                  exact ⟨5, 239, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 123 := by omega
                subst h_eq
                exact ⟨1, 245, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_124_126 : m ≤ 125
              ·
                by_cases h_124_125 : m ≤ 124
                ·
                  have h_eq : m = 124 := by omega
                  subst h_eq
                  exact ⟨5, 243, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 125 := by omega
                  subst h_eq
                  exact ⟨3, 247, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 126 := by omega
                subst h_eq
                exact ⟨5, 247, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
      ·
        by_cases h_127_151 : m ≤ 139
        ·
          by_cases h_127_139 : m ≤ 133
          ·
            by_cases h_127_133 : m ≤ 130
            ·
              by_cases h_127_130 : m ≤ 128
              ·
                by_cases h_127_128 : m ≤ 127
                ·
                  have h_eq : m = 127 := by omega
                  subst h_eq
                  exact ⟨5, 249, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 128 := by omega
                  subst h_eq
                  exact ⟨3, 253, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                by_cases h_129_130 : m ≤ 129
                ·
                  have h_eq : m = 129 := by omega
                  subst h_eq
                  exact ⟨13, 245, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 130 := by omega
                  subst h_eq
                  exact ⟨3, 257, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_131_133 : m ≤ 132
              ·
                by_cases h_131_132 : m ≤ 131
                ·
                  have h_eq : m = 131 := by omega
                  subst h_eq
                  exact ⟨1, 261, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 132 := by omega
                  subst h_eq
                  exact ⟨7, 257, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 133 := by omega
                subst h_eq
                exact ⟨3, 263, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_134_139 : m ≤ 136
            ·
              by_cases h_134_136 : m ≤ 135
              ·
                by_cases h_134_135 : m ≤ 134
                ·
                  have h_eq : m = 134 := by omega
                  subst h_eq
                  exact ⟨3, 265, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 135 := by omega
                  subst h_eq
                  exact ⟨11, 259, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 136 := by omega
                subst h_eq
                exact ⟨1, 271, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_137_139 : m ≤ 138
              ·
                by_cases h_137_138 : m ≤ 137
                ·
                  have h_eq : m = 137 := by omega
                  subst h_eq
                  exact ⟨9, 265, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 138 := by omega
                  subst h_eq
                  exact ⟨1, 275, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 139 := by omega
                subst h_eq
                exact ⟨5, 273, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_140_151 : m ≤ 145
          ·
            by_cases h_140_145 : m ≤ 142
            ·
              by_cases h_140_142 : m ≤ 141
              ·
                by_cases h_140_141 : m ≤ 140
                ·
                  have h_eq : m = 140 := by omega
                  subst h_eq
                  exact ⟨1, 279, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 141 := by omega
                  subst h_eq
                  exact ⟨5, 277, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 142 := by omega
                subst h_eq
                exact ⟨5, 279, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_143_145 : m ≤ 144
              ·
                by_cases h_143_144 : m ≤ 143
                ·
                  have h_eq : m = 143 := by omega
                  subst h_eq
                  exact ⟨15, 271, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 144 := by omega
                  subst h_eq
                  exact ⟨13, 275, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 145 := by omega
                subst h_eq
                exact ⟨1, 289, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_146_151 : m ≤ 148
            ·
              by_cases h_146_148 : m ≤ 147
              ·
                by_cases h_146_147 : m ≤ 146
                ·
                  have h_eq : m = 146 := by omega
                  subst h_eq
                  exact ⟨7, 285, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 147 := by omega
                  subst h_eq
                  exact ⟨19, 275, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 148 := by omega
                subst h_eq
                exact ⟨3, 293, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_149_151 : m ≤ 150
              ·
                by_cases h_149_150 : m ≤ 149
                ·
                  have h_eq : m = 149 := by omega
                  subst h_eq
                  exact ⟨3, 295, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 150 := by omega
                  subst h_eq
                  exact ⟨1, 299, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 151 := by omega
                subst h_eq
                exact ⟨25, 277, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
    ·
      by_cases h_152_200 : m ≤ 176
      ·
        by_cases h_152_176 : m ≤ 164
        ·
          by_cases h_152_164 : m ≤ 158
          ·
            by_cases h_152_158 : m ≤ 155
            ·
              by_cases h_152_155 : m ≤ 153
              ·
                by_cases h_152_153 : m ≤ 152
                ·
                  have h_eq : m = 152 := by omega
                  subst h_eq
                  exact ⟨7, 297, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 153 := by omega
                  subst h_eq
                  exact ⟨11, 295, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                by_cases h_154_155 : m ≤ 154
                ·
                  have h_eq : m = 154 := by omega
                  subst h_eq
                  exact ⟨9, 299, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 155 := by omega
                  subst h_eq
                  exact ⟨1, 309, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_156_158 : m ≤ 157
              ·
                by_cases h_156_157 : m ≤ 156
                ·
                  have h_eq : m = 156 := by omega
                  subst h_eq
                  exact ⟨5, 307, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 157 := by omega
                  subst h_eq
                  exact ⟨7, 307, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 158 := by omega
                subst h_eq
                exact ⟨1, 315, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_159_164 : m ≤ 161
            ·
              by_cases h_159_161 : m ≤ 160
              ·
                by_cases h_159_160 : m ≤ 159
                ·
                  have h_eq : m = 159 := by omega
                  subst h_eq
                  exact ⟨23, 295, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 160 := by omega
                  subst h_eq
                  exact ⟨7, 313, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 161 := by omega
                subst h_eq
                exact ⟨1, 321, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_162_164 : m ≤ 163
              ·
                by_cases h_162_163 : m ≤ 162
                ·
                  have h_eq : m = 162 := by omega
                  subst h_eq
                  exact ⟨5, 319, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 163 := by omega
                  subst h_eq
                  exact ⟨1, 325, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 164 := by omega
                subst h_eq
                exact ⟨3, 325, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_165_176 : m ≤ 170
          ·
            by_cases h_165_170 : m ≤ 167
            ·
              by_cases h_165_167 : m ≤ 166
              ·
                by_cases h_165_166 : m ≤ 165
                ·
                  have h_eq : m = 165 := by omega
                  subst h_eq
                  exact ⟨1, 329, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 166 := by omega
                  subst h_eq
                  exact ⟨7, 325, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 167 := by omega
                subst h_eq
                exact ⟨5, 329, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_168_170 : m ≤ 169
              ·
                by_cases h_168_169 : m ≤ 168
                ·
                  have h_eq : m = 168 := by omega
                  subst h_eq
                  exact ⟨1, 335, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 169 := by omega
                  subst h_eq
                  exact ⟨5, 333, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 170 := by omega
                subst h_eq
                exact ⟨7, 333, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_171_176 : m ≤ 173
            ·
              by_cases h_171_173 : m ≤ 172
              ·
                by_cases h_171_172 : m ≤ 171
                ·
                  have h_eq : m = 171 := by omega
                  subst h_eq
                  exact ⟨17, 325, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 172 := by omega
                  subst h_eq
                  exact ⟨7, 337, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 173 := by omega
                subst h_eq
                exact ⟨1, 345, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_174_176 : m ≤ 175
              ·
                by_cases h_174_175 : m ≤ 174
                ·
                  have h_eq : m = 174 := by omega
                  subst h_eq
                  exact ⟨13, 335, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 175 := by omega
                  subst h_eq
                  exact ⟨1, 349, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 176 := by omega
                subst h_eq
                exact ⟨5, 347, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
      ·
        by_cases h_177_200 : m ≤ 188
        ·
          by_cases h_177_188 : m ≤ 182
          ·
            by_cases h_177_182 : m ≤ 179
            ·
              by_cases h_177_179 : m ≤ 178
              ·
                by_cases h_177_178 : m ≤ 177
                ·
                  have h_eq : m = 177 := by omega
                  subst h_eq
                  exact ⟨5, 349, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 178 := by omega
                  subst h_eq
                  exact ⟨5, 351, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 179 := by omega
                subst h_eq
                exact ⟨15, 343, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_180_182 : m ≤ 181
              ·
                by_cases h_180_181 : m ≤ 180
                ·
                  have h_eq : m = 180 := by omega
                  subst h_eq
                  exact ⟨11, 349, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 181 := by omega
                  subst h_eq
                  exact ⟨5, 357, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 182 := by omega
                subst h_eq
                exact ⟨5, 359, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_183_188 : m ≤ 185
            ·
              by_cases h_183_185 : m ≤ 184
              ·
                by_cases h_183_184 : m ≤ 183
                ·
                  have h_eq : m = 183 := by omega
                  subst h_eq
                  exact ⟨5, 361, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 184 := by omega
                  subst h_eq
                  exact ⟨3, 365, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 185 := by omega
                subst h_eq
                exact ⟨3, 367, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_186_188 : m ≤ 187
              ·
                by_cases h_186_187 : m ≤ 186
                ·
                  have h_eq : m = 186 := by omega
                  subst h_eq
                  exact ⟨1, 371, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 187 := by omega
                  subst h_eq
                  exact ⟨7, 367, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 188 := by omega
                subst h_eq
                exact ⟨1, 375, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
        ·
          by_cases h_189_200 : m ≤ 194
          ·
            by_cases h_189_194 : m ≤ 191
            ·
              by_cases h_189_191 : m ≤ 190
              ·
                by_cases h_189_190 : m ≤ 189
                ·
                  have h_eq : m = 189 := by omega
                  subst h_eq
                  exact ⟨13, 365, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 190 := by omega
                  subst h_eq
                  exact ⟨1, 379, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 191 := by omega
                subst h_eq
                exact ⟨11, 371, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_192_194 : m ≤ 193
              ·
                by_cases h_192_193 : m ≤ 192
                ·
                  have h_eq : m = 192 := by omega
                  subst h_eq
                  exact ⟨7, 377, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 193 := by omega
                  subst h_eq
                  exact ⟨11, 375, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 194 := by omega
                subst h_eq
                exact ⟨9, 379, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
          ·
            by_cases h_195_200 : m ≤ 197
            ·
              by_cases h_195_197 : m ≤ 196
              ·
                by_cases h_195_196 : m ≤ 195
                ·
                  have h_eq : m = 195 := by omega
                  subst h_eq
                  exact ⟨7, 383, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 196 := by omega
                  subst h_eq
                  exact ⟨1, 391, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 197 := by omega
                subst h_eq
                exact ⟨15, 379, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
            ·
              by_cases h_198_200 : m ≤ 199
              ·
                by_cases h_198_199 : m ≤ 198
                ·
                  have h_eq : m = 198 := by omega
                  subst h_eq
                  exact ⟨23, 373, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
                ·
                  have h_eq : m = 199 := by omega
                  subst h_eq
                  exact ⟨3, 395, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
              ·
                have h_eq : m = 200 := by omega
                subst h_eq
                exact ⟨1, 399, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
