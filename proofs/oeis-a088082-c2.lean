import OMAStatements.S_oeis_a088082_c2

open OMA.S_oeis_a088082_c2

private theorem step {n a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (h : a < b ∧ b ≤ 569 ∧ n + 1 ∣ b - a) (prev : Covers 569 n) :
    Covers 569 (n + 1) := by
  intro r hr hle
  by_cases e : r = n + 1
  · subst r
    exact ⟨a, b, ha, hb, h⟩
  exact prev r hr (by omega)

private theorem c0 : Covers 569 0 := by
  intro r hr h
  omega

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p241 : Nat.Prime 241 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p263 : Nat.Prime 263 := by norm_num
private theorem p269 : Nat.Prime 269 := by norm_num
private theorem p271 : Nat.Prime 271 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p281 : Nat.Prime 281 := by norm_num
private theorem p283 : Nat.Prime 283 := by norm_num
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p307 : Nat.Prime 307 := by norm_num
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem p317 : Nat.Prime 317 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p349 : Nat.Prime 349 := by norm_num
private theorem p353 : Nat.Prime 353 := by norm_num
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p373 : Nat.Prime 373 := by norm_num
private theorem p379 : Nat.Prime 379 := by norm_num
private theorem p389 : Nat.Prime 389 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p419 : Nat.Prime 419 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p439 : Nat.Prime 439 := by norm_num
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p461 : Nat.Prime 461 := by norm_num
private theorem p479 : Nat.Prime 479 := by norm_num
private theorem p487 : Nat.Prime 487 := by norm_num
private theorem p491 : Nat.Prime 491 := by norm_num
private theorem p499 : Nat.Prime 499 := by norm_num
private theorem p503 : Nat.Prime 503 := by norm_num
private theorem p509 : Nat.Prime 509 := by norm_num
private theorem p521 : Nat.Prime 521 := by norm_num
private theorem p541 : Nat.Prime 541 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p557 : Nat.Prime 557 := by norm_num
private theorem p569 : Nat.Prime 569 := by norm_num
private theorem p577 : Nat.Prime 577 := by norm_num
private theorem c1 : Covers 569 1 := step (n := 0) p2 p3 (by decide) c0
private theorem c2 : Covers 569 2 := step (n := 1) p3 p5 (by decide) c1
private theorem c3 : Covers 569 3 := step (n := 2) p2 p5 (by decide) c2
private theorem c4 : Covers 569 4 := step (n := 3) p3 p7 (by decide) c3
private theorem c5 : Covers 569 5 := step (n := 4) p2 p7 (by decide) c4
private theorem c6 : Covers 569 6 := step (n := 5) p5 p11 (by decide) c5
private theorem c7 : Covers 569 7 := step (n := 6) p3 p17 (by decide) c6
private theorem c8 : Covers 569 8 := step (n := 7) p3 p11 (by decide) c7
private theorem c9 : Covers 569 9 := step (n := 8) p2 p11 (by decide) c8
private theorem c10 : Covers 569 10 := step (n := 9) p3 p13 (by decide) c9
private theorem c11 : Covers 569 11 := step (n := 10) p2 p13 (by decide) c10
private theorem c12 : Covers 569 12 := step (n := 11) p5 p17 (by decide) c11
private theorem c13 : Covers 569 13 := step (n := 12) p3 p29 (by decide) c12
private theorem c14 : Covers 569 14 := step (n := 13) p3 p17 (by decide) c13
private theorem c15 : Covers 569 15 := step (n := 14) p2 p17 (by decide) c14
private theorem c16 : Covers 569 16 := step (n := 15) p3 p19 (by decide) c15
private theorem c17 : Covers 569 17 := step (n := 16) p2 p19 (by decide) c16
private theorem c18 : Covers 569 18 := step (n := 17) p5 p23 (by decide) c17
private theorem c19 : Covers 569 19 := step (n := 18) p3 p41 (by decide) c18
private theorem c20 : Covers 569 20 := step (n := 19) p3 p23 (by decide) c19
private theorem c21 : Covers 569 21 := step (n := 20) p2 p23 (by decide) c20
private theorem c22 : Covers 569 22 := step (n := 21) p7 p29 (by decide) c21
private theorem c23 : Covers 569 23 := step (n := 22) p7 p53 (by decide) c22
private theorem c24 : Covers 569 24 := step (n := 23) p5 p29 (by decide) c23
private theorem c25 : Covers 569 25 := step (n := 24) p3 p53 (by decide) c24
private theorem c26 : Covers 569 26 := step (n := 25) p3 p29 (by decide) c25
private theorem c27 : Covers 569 27 := step (n := 26) p2 p29 (by decide) c26
private theorem c28 : Covers 569 28 := step (n := 27) p3 p31 (by decide) c27
private theorem c29 : Covers 569 29 := step (n := 28) p2 p31 (by decide) c28
private theorem c30 : Covers 569 30 := step (n := 29) p7 p37 (by decide) c29
private theorem c31 : Covers 569 31 := step (n := 30) p5 p67 (by decide) c30
private theorem c32 : Covers 569 32 := step (n := 31) p5 p37 (by decide) c31
private theorem c33 : Covers 569 33 := step (n := 32) p5 p71 (by decide) c32
private theorem c34 : Covers 569 34 := step (n := 33) p3 p37 (by decide) c33
private theorem c35 : Covers 569 35 := step (n := 34) p2 p37 (by decide) c34
private theorem c36 : Covers 569 36 := step (n := 35) p5 p41 (by decide) c35
private theorem c37 : Covers 569 37 := step (n := 36) p5 p79 (by decide) c36
private theorem c38 : Covers 569 38 := step (n := 37) p3 p41 (by decide) c37
private theorem c39 : Covers 569 39 := step (n := 38) p2 p41 (by decide) c38
private theorem c40 : Covers 569 40 := step (n := 39) p3 p43 (by decide) c39
private theorem c41 : Covers 569 41 := step (n := 40) p2 p43 (by decide) c40
private theorem c42 : Covers 569 42 := step (n := 41) p5 p47 (by decide) c41
private theorem c43 : Covers 569 43 := step (n := 42) p3 p89 (by decide) c42
private theorem c44 : Covers 569 44 := step (n := 43) p3 p47 (by decide) c43
private theorem c45 : Covers 569 45 := step (n := 44) p2 p47 (by decide) c44
private theorem c46 : Covers 569 46 := step (n := 45) p7 p53 (by decide) c45
private theorem c47 : Covers 569 47 := step (n := 46) p3 p97 (by decide) c46
private theorem c48 : Covers 569 48 := step (n := 47) p5 p53 (by decide) c47
private theorem c49 : Covers 569 49 := step (n := 48) p3 p101 (by decide) c48
private theorem c50 : Covers 569 50 := step (n := 49) p3 p53 (by decide) c49
private theorem c51 : Covers 569 51 := step (n := 50) p2 p53 (by decide) c50
private theorem c52 : Covers 569 52 := step (n := 51) p7 p59 (by decide) c51
private theorem c53 : Covers 569 53 := step (n := 52) p3 p109 (by decide) c52
private theorem c54 : Covers 569 54 := step (n := 53) p5 p59 (by decide) c53
private theorem c55 : Covers 569 55 := step (n := 54) p3 p113 (by decide) c54
private theorem c56 : Covers 569 56 := step (n := 55) p3 p59 (by decide) c55
private theorem c57 : Covers 569 57 := step (n := 56) p2 p59 (by decide) c56
private theorem c58 : Covers 569 58 := step (n := 57) p3 p61 (by decide) c57
private theorem c59 : Covers 569 59 := step (n := 58) p2 p61 (by decide) c58
private theorem c60 : Covers 569 60 := step (n := 59) p7 p67 (by decide) c59
private theorem c61 : Covers 569 61 := step (n := 60) p5 p127 (by decide) c60
private theorem c62 : Covers 569 62 := step (n := 61) p5 p67 (by decide) c61
private theorem c63 : Covers 569 63 := step (n := 62) p5 p131 (by decide) c62
private theorem c64 : Covers 569 64 := step (n := 63) p3 p67 (by decide) c63
private theorem c65 : Covers 569 65 := step (n := 64) p2 p67 (by decide) c64
private theorem c66 : Covers 569 66 := step (n := 65) p5 p71 (by decide) c65
private theorem c67 : Covers 569 67 := step (n := 66) p3 p137 (by decide) c66
private theorem c68 : Covers 569 68 := step (n := 67) p3 p71 (by decide) c67
private theorem c69 : Covers 569 69 := step (n := 68) p2 p71 (by decide) c68
private theorem c70 : Covers 569 70 := step (n := 69) p3 p73 (by decide) c69
private theorem c71 : Covers 569 71 := step (n := 70) p2 p73 (by decide) c70
private theorem c72 : Covers 569 72 := step (n := 71) p7 p79 (by decide) c71
private theorem c73 : Covers 569 73 := step (n := 72) p3 p149 (by decide) c72
private theorem c74 : Covers 569 74 := step (n := 73) p5 p79 (by decide) c73
private theorem c75 : Covers 569 75 := step (n := 74) p7 p157 (by decide) c74
private theorem c76 : Covers 569 76 := step (n := 75) p3 p79 (by decide) c75
private theorem c77 : Covers 569 77 := step (n := 76) p2 p79 (by decide) c76
private theorem c78 : Covers 569 78 := step (n := 77) p5 p83 (by decide) c77
private theorem c79 : Covers 569 79 := step (n := 78) p5 p163 (by decide) c78
private theorem c80 : Covers 569 80 := step (n := 79) p3 p83 (by decide) c79
private theorem c81 : Covers 569 81 := step (n := 80) p2 p83 (by decide) c80
private theorem c82 : Covers 569 82 := step (n := 81) p7 p89 (by decide) c81
private theorem c83 : Covers 569 83 := step (n := 82) p7 p173 (by decide) c82
private theorem c84 : Covers 569 84 := step (n := 83) p5 p89 (by decide) c83
private theorem c85 : Covers 569 85 := step (n := 84) p3 p173 (by decide) c84
private theorem c86 : Covers 569 86 := step (n := 85) p3 p89 (by decide) c85
private theorem c87 : Covers 569 87 := step (n := 86) p2 p89 (by decide) c86
private theorem c88 : Covers 569 88 := step (n := 87) p13 p101 (by decide) c87
private theorem c89 : Covers 569 89 := step (n := 88) p3 p181 (by decide) c88
private theorem c90 : Covers 569 90 := step (n := 89) p7 p97 (by decide) c89
private theorem c91 : Covers 569 91 := step (n := 90) p11 p193 (by decide) c90
private theorem c92 : Covers 569 92 := step (n := 91) p5 p97 (by decide) c91
private theorem c93 : Covers 569 93 := step (n := 92) p5 p191 (by decide) c92
private theorem c94 : Covers 569 94 := step (n := 93) p3 p97 (by decide) c93
private theorem c95 : Covers 569 95 := step (n := 94) p2 p97 (by decide) c94
private theorem c96 : Covers 569 96 := step (n := 95) p5 p101 (by decide) c95
private theorem c97 : Covers 569 97 := step (n := 96) p3 p197 (by decide) c96
private theorem c98 : Covers 569 98 := step (n := 97) p3 p101 (by decide) c97
private theorem c99 : Covers 569 99 := step (n := 98) p2 p101 (by decide) c98
private theorem c100 : Covers 569 100 := step (n := 99) p3 p103 (by decide) c99
private theorem c101 : Covers 569 101 := step (n := 100) p2 p103 (by decide) c100
private theorem c102 : Covers 569 102 := step (n := 101) p5 p107 (by decide) c101
private theorem c103 : Covers 569 103 := step (n := 102) p5 p211 (by decide) c102
private theorem c104 : Covers 569 104 := step (n := 103) p3 p107 (by decide) c103
private theorem c105 : Covers 569 105 := step (n := 104) p2 p107 (by decide) c104
private theorem c106 : Covers 569 106 := step (n := 105) p3 p109 (by decide) c105
private theorem c107 : Covers 569 107 := step (n := 106) p2 p109 (by decide) c106
private theorem c108 : Covers 569 108 := step (n := 107) p5 p113 (by decide) c107
private theorem c109 : Covers 569 109 := step (n := 108) p5 p223 (by decide) c108
private theorem c110 : Covers 569 110 := step (n := 109) p3 p113 (by decide) c109
private theorem c111 : Covers 569 111 := step (n := 110) p2 p113 (by decide) c110
private theorem c112 : Covers 569 112 := step (n := 111) p19 p131 (by decide) c111
private theorem c113 : Covers 569 113 := step (n := 112) p3 p229 (by decide) c112
private theorem c114 : Covers 569 114 := step (n := 113) p13 p127 (by decide) c113
private theorem c115 : Covers 569 115 := step (n := 114) p3 p233 (by decide) c114
private theorem c116 : Covers 569 116 := step (n := 115) p11 p127 (by decide) c115
private theorem c117 : Covers 569 117 := step (n := 116) p5 p239 (by decide) c116
private theorem c118 : Covers 569 118 := step (n := 117) p13 p131 (by decide) c117
private theorem c119 : Covers 569 119 := step (n := 118) p3 p241 (by decide) c118
private theorem c120 : Covers 569 120 := step (n := 119) p7 p127 (by decide) c119
private theorem c121 : Covers 569 121 := step (n := 120) p29 p271 (by decide) c120
private theorem c122 : Covers 569 122 := step (n := 121) p5 p127 (by decide) c121
private theorem c123 : Covers 569 123 := step (n := 122) p5 p251 (by decide) c122
private theorem c124 : Covers 569 124 := step (n := 123) p3 p127 (by decide) c123
private theorem c125 : Covers 569 125 := step (n := 124) p2 p127 (by decide) c124
private theorem c126 : Covers 569 126 := step (n := 125) p5 p131 (by decide) c125
private theorem c127 : Covers 569 127 := step (n := 126) p3 p257 (by decide) c126
private theorem c128 : Covers 569 128 := step (n := 127) p3 p131 (by decide) c127
private theorem c129 : Covers 569 129 := step (n := 128) p2 p131 (by decide) c128
private theorem c130 : Covers 569 130 := step (n := 129) p7 p137 (by decide) c129
private theorem c131 : Covers 569 131 := step (n := 130) p7 p269 (by decide) c130
private theorem c132 : Covers 569 132 := step (n := 131) p5 p137 (by decide) c131
private theorem c133 : Covers 569 133 := step (n := 132) p3 p269 (by decide) c132
private theorem c134 : Covers 569 134 := step (n := 133) p3 p137 (by decide) c133
private theorem c135 : Covers 569 135 := step (n := 134) p2 p137 (by decide) c134
private theorem c136 : Covers 569 136 := step (n := 135) p3 p139 (by decide) c135
private theorem c137 : Covers 569 137 := step (n := 136) p2 p139 (by decide) c136
private theorem c138 : Covers 569 138 := step (n := 137) p11 p149 (by decide) c137
private theorem c139 : Covers 569 139 := step (n := 138) p3 p281 (by decide) c138
private theorem c140 : Covers 569 140 := step (n := 139) p11 p151 (by decide) c139
private theorem c141 : Covers 569 141 := step (n := 140) p11 p293 (by decide) c140
private theorem c142 : Covers 569 142 := step (n := 141) p7 p149 (by decide) c141
private theorem c143 : Covers 569 143 := step (n := 142) p7 p293 (by decide) c142
private theorem c144 : Covers 569 144 := step (n := 143) p5 p149 (by decide) c143
private theorem c145 : Covers 569 145 := step (n := 144) p3 p293 (by decide) c144
private theorem c146 : Covers 569 146 := step (n := 145) p3 p149 (by decide) c145
private theorem c147 : Covers 569 147 := step (n := 146) p2 p149 (by decide) c146
private theorem c148 : Covers 569 148 := step (n := 147) p3 p151 (by decide) c147
private theorem c149 : Covers 569 149 := step (n := 148) p2 p151 (by decide) c148
private theorem c150 : Covers 569 150 := step (n := 149) p7 p157 (by decide) c149
private theorem c151 : Covers 569 151 := step (n := 150) p5 p307 (by decide) c150
private theorem c152 : Covers 569 152 := step (n := 151) p5 p157 (by decide) c151
private theorem c153 : Covers 569 153 := step (n := 152) p5 p311 (by decide) c152
private theorem c154 : Covers 569 154 := step (n := 153) p3 p157 (by decide) c153
private theorem c155 : Covers 569 155 := step (n := 154) p2 p157 (by decide) c154
private theorem c156 : Covers 569 156 := step (n := 155) p7 p163 (by decide) c155
private theorem c157 : Covers 569 157 := step (n := 156) p3 p317 (by decide) c156
private theorem c158 : Covers 569 158 := step (n := 157) p5 p163 (by decide) c157
private theorem c159 : Covers 569 159 := step (n := 158) p13 p331 (by decide) c158
private theorem c160 : Covers 569 160 := step (n := 159) p3 p163 (by decide) c159
private theorem c161 : Covers 569 161 := step (n := 160) p2 p163 (by decide) c160
private theorem c162 : Covers 569 162 := step (n := 161) p5 p167 (by decide) c161
private theorem c163 : Covers 569 163 := step (n := 162) p5 p331 (by decide) c162
private theorem c164 : Covers 569 164 := step (n := 163) p3 p167 (by decide) c163
private theorem c165 : Covers 569 165 := step (n := 164) p2 p167 (by decide) c164
private theorem c166 : Covers 569 166 := step (n := 165) p7 p173 (by decide) c165
private theorem c167 : Covers 569 167 := step (n := 166) p3 p337 (by decide) c166
private theorem c168 : Covers 569 168 := step (n := 167) p5 p173 (by decide) c167
private theorem c169 : Covers 569 169 := step (n := 168) p11 p349 (by decide) c168
private theorem c170 : Covers 569 170 := step (n := 169) p3 p173 (by decide) c169
private theorem c171 : Covers 569 171 := step (n := 170) p2 p173 (by decide) c170
private theorem c172 : Covers 569 172 := step (n := 171) p7 p179 (by decide) c171
private theorem c173 : Covers 569 173 := step (n := 172) p3 p349 (by decide) c172
private theorem c174 : Covers 569 174 := step (n := 173) p5 p179 (by decide) c173
private theorem c175 : Covers 569 175 := step (n := 174) p3 p353 (by decide) c174
private theorem c176 : Covers 569 176 := step (n := 175) p3 p179 (by decide) c175
private theorem c177 : Covers 569 177 := step (n := 176) p2 p179 (by decide) c176
private theorem c178 : Covers 569 178 := step (n := 177) p3 p181 (by decide) c177
private theorem c179 : Covers 569 179 := step (n := 178) p2 p181 (by decide) c178
private theorem c180 : Covers 569 180 := step (n := 179) p11 p191 (by decide) c179
private theorem c181 : Covers 569 181 := step (n := 180) p5 p367 (by decide) c180
private theorem c182 : Covers 569 182 := step (n := 181) p11 p193 (by decide) c181
private theorem c183 : Covers 569 183 := step (n := 182) p7 p373 (by decide) c182
private theorem c184 : Covers 569 184 := step (n := 183) p7 p191 (by decide) c183
private theorem c185 : Covers 569 185 := step (n := 184) p3 p373 (by decide) c184
private theorem c186 : Covers 569 186 := step (n := 185) p5 p191 (by decide) c185
private theorem c187 : Covers 569 187 := step (n := 186) p5 p379 (by decide) c186
private theorem c188 : Covers 569 188 := step (n := 187) p3 p191 (by decide) c187
private theorem c189 : Covers 569 189 := step (n := 188) p2 p191 (by decide) c188
private theorem c190 : Covers 569 190 := step (n := 189) p3 p193 (by decide) c189
private theorem c191 : Covers 569 191 := step (n := 190) p2 p193 (by decide) c190
private theorem c192 : Covers 569 192 := step (n := 191) p5 p197 (by decide) c191
private theorem c193 : Covers 569 193 := step (n := 192) p3 p389 (by decide) c192
private theorem c194 : Covers 569 194 := step (n := 193) p3 p197 (by decide) c193
private theorem c195 : Covers 569 195 := step (n := 194) p2 p197 (by decide) c194
private theorem c196 : Covers 569 196 := step (n := 195) p3 p199 (by decide) c195
private theorem c197 : Covers 569 197 := step (n := 196) p2 p199 (by decide) c196
private theorem c198 : Covers 569 198 := step (n := 197) p13 p211 (by decide) c197
private theorem c199 : Covers 569 199 := step (n := 198) p3 p401 (by decide) c198
private theorem c200 : Covers 569 200 := step (n := 199) p11 p211 (by decide) c199
private theorem c201 : Covers 569 201 := step (n := 200) p7 p409 (by decide) c200
private theorem c202 : Covers 569 202 := step (n := 201) p31 p233 (by decide) c201
private theorem c203 : Covers 569 203 := step (n := 202) p3 p409 (by decide) c202
private theorem c204 : Covers 569 204 := step (n := 203) p7 p211 (by decide) c203
private theorem c205 : Covers 569 205 := step (n := 204) p11 p421 (by decide) c204
private theorem c206 : Covers 569 206 := step (n := 205) p5 p211 (by decide) c205
private theorem c207 : Covers 569 207 := step (n := 206) p5 p419 (by decide) c206
private theorem c208 : Covers 569 208 := step (n := 207) p3 p211 (by decide) c207
private theorem c209 : Covers 569 209 := step (n := 208) p2 p211 (by decide) c208
private theorem c210 : Covers 569 210 := step (n := 209) p13 p223 (by decide) c209
private theorem c211 : Covers 569 211 := step (n := 210) p11 p433 (by decide) c210
private theorem c212 : Covers 569 212 := step (n := 211) p11 p223 (by decide) c211
private theorem c213 : Covers 569 213 := step (n := 212) p5 p431 (by decide) c212
private theorem c214 : Covers 569 214 := step (n := 213) p13 p227 (by decide) c213
private theorem c215 : Covers 569 215 := step (n := 214) p3 p433 (by decide) c214
private theorem c216 : Covers 569 216 := step (n := 215) p7 p223 (by decide) c215
private theorem c217 : Covers 569 217 := step (n := 216) p5 p439 (by decide) c216
private theorem c218 : Covers 569 218 := step (n := 217) p5 p223 (by decide) c217
private theorem c219 : Covers 569 219 := step (n := 218) p5 p443 (by decide) c218
private theorem c220 : Covers 569 220 := step (n := 219) p3 p223 (by decide) c219
private theorem c221 : Covers 569 221 := step (n := 220) p2 p223 (by decide) c220
private theorem c222 : Covers 569 222 := step (n := 221) p5 p227 (by decide) c221
private theorem c223 : Covers 569 223 := step (n := 222) p3 p449 (by decide) c222
private theorem c224 : Covers 569 224 := step (n := 223) p3 p227 (by decide) c223
private theorem c225 : Covers 569 225 := step (n := 224) p2 p227 (by decide) c224
private theorem c226 : Covers 569 226 := step (n := 225) p3 p229 (by decide) c225
private theorem c227 : Covers 569 227 := step (n := 226) p2 p229 (by decide) c226
private theorem c228 : Covers 569 228 := step (n := 227) p5 p233 (by decide) c227
private theorem c229 : Covers 569 229 := step (n := 228) p3 p461 (by decide) c228
private theorem c230 : Covers 569 230 := step (n := 229) p3 p233 (by decide) c229
private theorem c231 : Covers 569 231 := step (n := 230) p2 p233 (by decide) c230
private theorem c232 : Covers 569 232 := step (n := 231) p7 p239 (by decide) c231
private theorem c233 : Covers 569 233 := step (n := 232) p13 p479 (by decide) c232
private theorem c234 : Covers 569 234 := step (n := 233) p5 p239 (by decide) c233
private theorem c235 : Covers 569 235 := step (n := 234) p17 p487 (by decide) c234
private theorem c236 : Covers 569 236 := step (n := 235) p3 p239 (by decide) c235
private theorem c237 : Covers 569 237 := step (n := 236) p2 p239 (by decide) c236
private theorem c238 : Covers 569 238 := step (n := 237) p3 p241 (by decide) c237
private theorem c239 : Covers 569 239 := step (n := 238) p2 p241 (by decide) c238
private theorem c240 : Covers 569 240 := step (n := 239) p11 p251 (by decide) c239
private theorem c241 : Covers 569 241 := step (n := 240) p5 p487 (by decide) c240
private theorem c242 : Covers 569 242 := step (n := 241) p29 p271 (by decide) c241
private theorem c243 : Covers 569 243 := step (n := 242) p5 p491 (by decide) c242
private theorem c244 : Covers 569 244 := step (n := 243) p7 p251 (by decide) c243
private theorem c245 : Covers 569 245 := step (n := 244) p13 p503 (by decide) c244
private theorem c246 : Covers 569 246 := step (n := 245) p5 p251 (by decide) c245
private theorem c247 : Covers 569 247 := step (n := 246) p5 p499 (by decide) c246
private theorem c248 : Covers 569 248 := step (n := 247) p3 p251 (by decide) c247
private theorem c249 : Covers 569 249 := step (n := 248) p2 p251 (by decide) c248
private theorem c250 : Covers 569 250 := step (n := 249) p7 p257 (by decide) c249
private theorem c251 : Covers 569 251 := step (n := 250) p7 p509 (by decide) c250
private theorem c252 : Covers 569 252 := step (n := 251) p5 p257 (by decide) c251
private theorem c253 : Covers 569 253 := step (n := 252) p3 p509 (by decide) c252
private theorem c254 : Covers 569 254 := step (n := 253) p3 p257 (by decide) c253
private theorem c255 : Covers 569 255 := step (n := 254) p2 p257 (by decide) c254
private theorem c256 : Covers 569 256 := step (n := 255) p7 p263 (by decide) c255
private theorem c257 : Covers 569 257 := step (n := 256) p7 p521 (by decide) c256
private theorem c258 : Covers 569 258 := step (n := 257) p5 p263 (by decide) c257
private theorem c259 : Covers 569 259 := step (n := 258) p3 p521 (by decide) c258
private theorem c260 : Covers 569 260 := step (n := 259) p3 p263 (by decide) c259
private theorem c261 : Covers 569 261 := step (n := 260) p2 p263 (by decide) c260
private theorem c262 : Covers 569 262 := step (n := 261) p7 p269 (by decide) c261
private theorem c263 : Covers 569 263 := step (n := 262) p31 p557 (by decide) c262
private theorem c264 : Covers 569 264 := step (n := 263) p5 p269 (by decide) c263
private theorem c265 : Covers 569 265 := step (n := 264) p11 p541 (by decide) c264
private theorem c266 : Covers 569 266 := step (n := 265) p3 p269 (by decide) c265
private theorem c267 : Covers 569 267 := step (n := 266) p2 p269 (by decide) c266
private theorem c268 : Covers 569 268 := step (n := 267) p3 p271 (by decide) c267
private theorem c269 : Covers 569 269 := step (n := 268) p2 p271 (by decide) c268
private theorem c270 : Covers 569 270 := step (n := 269) p7 p277 (by decide) c269
private theorem c271 : Covers 569 271 := step (n := 270) p5 p547 (by decide) c270
private theorem c272 : Covers 569 272 := step (n := 271) p5 p277 (by decide) c271
private theorem c273 : Covers 569 273 := step (n := 272) p11 p557 (by decide) c272
private theorem c274 : Covers 569 274 := step (n := 273) p3 p277 (by decide) c273
private theorem c275 : Covers 569 275 := step (n := 274) p2 p277 (by decide) c274
private theorem c276 : Covers 569 276 := step (n := 275) p5 p281 (by decide) c275
private theorem c277 : Covers 569 277 := step (n := 276) p3 p557 (by decide) c276
private theorem c278 : Covers 569 278 := step (n := 277) p3 p281 (by decide) c277
private theorem c279 : Covers 569 279 := step (n := 278) p2 p281 (by decide) c278
private theorem c280 : Covers 569 280 := step (n := 279) p3 p283 (by decide) c279
private theorem c281 : Covers 569 281 := step (n := 280) p2 p283 (by decide) c280
private theorem c282 : Covers 569 282 := step (n := 281) p11 p293 (by decide) c281
private theorem c283 : Covers 569 283 := step (n := 282) p3 p569 (by decide) c282
private theorem c284 : Covers 569 284 := step (n := 283) p23 p307 (by decide) c283

private theorem gap (x : ℕ) (hx : Covers x 285) : 569 < x := by
  obtain ⟨a, b, ha, hb, hab, hbx, k, hk⟩ := hx 285 (by decide) le_rfl
  have h := ha.two_le
  by_contra! he
  have d : b = a + 285 := by omega
  rcases ha.eq_two_or_odd with e | e
  · have : b = 287 := by omega
    rw [this] at hb
    exact (by norm_num : ¬ Nat.Prime 287) hb
  rcases hb.eq_two_or_odd with f | f <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088082_c2.main) := by
  intro conj
  have upper : Covers 577 285 := by
    intro r hr hle
    by_cases e : r = 285
    · subst r
      exact ⟨7, 577, p7, p577, by decide⟩
    obtain ⟨a,b,ha,hb,hab,hb',hd⟩ := c284 r hr (by omega)
    exact ⟨a,b,ha,hb,hab,by omega,hd⟩
  classical
  have least (n x : ℕ) (hx : x.Prime ∧ Covers x n) : ∃ y, Value n y := by
    have ex : ∃ z : ℕ, z.Prime ∧ Covers z n := ⟨x, hx⟩
    exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hz => Nat.find_min' ex hz⟩
  obtain ⟨p, hp⟩ := least 284 569 ⟨p569, c284⟩
  obtain ⟨q, hq⟩ := least 285 577 ⟨p577, upper⟩
  have le : p ≤ 569 := hp.2 ⟨p569, c284⟩
  have lt : p < q := lt_of_le_of_lt le (gap q hq.1.2)
  exact (by norm_num : ¬ Nat.Prime 285) (conj 284 ⟨by decide, p, q, hp, hq, lt⟩)

