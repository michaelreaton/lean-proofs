import BlockTower.BlockTowerTail
import BlockTower.BlockTowerCert00
import BlockTower.BlockTowerCert01
import BlockTower.BlockTowerCert02
import BlockTower.BlockTowerCert03
import BlockTower.BlockTowerCert04
import BlockTower.BlockTowerCert05
import BlockTower.BlockTowerCert06
import BlockTower.BlockTowerCert07
import BlockTower.BlockTowerCert08
import BlockTower.BlockTowerCert09
import BlockTower.BlockTowerCert10
import BlockTower.BlockTowerCert11
import BlockTower.BlockTowerCert12
import BlockTower.BlockTowerCert13
import BlockTower.BlockTowerCert14
import BlockTower.BlockTowerCert15
import BlockTower.BlockTowerCert16
import BlockTower.BlockTowerCert17
import BlockTower.BlockTowerCert18
import BlockTower.BlockTowerCert19
import BlockTower.BlockTowerCert20
import BlockTower.BlockTowerCert21
import BlockTower.BlockTowerCert22
import BlockTower.BlockTowerCert23
import BlockTower.BlockTowerCert24
import BlockTower.BlockTowerCert25

/-!
# Single counterweight towers at the loaded-spine optimum: the theorems

* `mainStatement`: no single tower on any shield for `N ≥ 52`;
* `shieldOneStatement`: none on shield one for `N ≥ 22`;
* `shieldTwoStatement`: none on shields one or two for `N ≥ 36`.

The finite range `22 ≤ N ≤ 255` is the kernel replay of the certificates in
`BlockTowerCert00`–`BlockTowerCert25` through `checkN_sound`; `N ≥ 256` is `tail_noTower`.
-/

namespace BlockTower

lemma NoSingleTower.mono {N : ℕ} {J J' : ℕ → Prop} (h : NoSingleTower N J)
    (hJ : ∀ j, j < N → J' j → J j) : NoSingleTower N J' := by
  intro k t hopt hV j hj1 hjk hJ' hex
  exact h k t hopt hV j hj1 hjk (hJ j (by omega) hJ') hex

theorem finite_one (N : ℕ) (h1 : 22 ≤ N) (h2 : N ≤ 35) :
    NoSingleTower N (fun j => j ≤ 1) := by
  interval_cases N
  · exact checkN_sound (by norm_num) cert22
  · exact checkN_sound (by norm_num) cert23
  · exact checkN_sound (by norm_num) cert24
  · exact checkN_sound (by norm_num) cert25
  · exact checkN_sound (by norm_num) cert26
  · exact checkN_sound (by norm_num) cert27
  · exact checkN_sound (by norm_num) cert28
  · exact checkN_sound (by norm_num) cert29
  · exact checkN_sound (by norm_num) cert30
  · exact checkN_sound (by norm_num) cert31
  · exact checkN_sound (by norm_num) cert32
  · exact checkN_sound (by norm_num) cert33
  · exact checkN_sound (by norm_num) cert34
  · exact checkN_sound (by norm_num) cert35

theorem finite_two (N : ℕ) (h1 : 36 ≤ N) (h2 : N ≤ 51) :
    NoSingleTower N (fun j => j ≤ 2) := by
  interval_cases N
  · exact checkN_sound (by norm_num) cert36
  · exact checkN_sound (by norm_num) cert37
  · exact checkN_sound (by norm_num) cert38
  · exact checkN_sound (by norm_num) cert39
  · exact checkN_sound (by norm_num) cert40
  · exact checkN_sound (by norm_num) cert41
  · exact checkN_sound (by norm_num) cert42
  · exact checkN_sound (by norm_num) cert43
  · exact checkN_sound (by norm_num) cert44
  · exact checkN_sound (by norm_num) cert45
  · exact checkN_sound (by norm_num) cert46
  · exact checkN_sound (by norm_num) cert47
  · exact checkN_sound (by norm_num) cert48
  · exact checkN_sound (by norm_num) cert49
  · exact checkN_sound (by norm_num) cert50
  · exact checkN_sound (by norm_num) cert51

theorem finite_all (N : ℕ) (h1 : 52 ≤ N) (h2 : N ≤ 255) :
    NoSingleTower N (fun j => j ≤ 1000000) := by
  interval_cases N
  · exact checkN_sound (by norm_num) cert52
  · exact checkN_sound (by norm_num) cert53
  · exact checkN_sound (by norm_num) cert54
  · exact checkN_sound (by norm_num) cert55
  · exact checkN_sound (by norm_num) cert56
  · exact checkN_sound (by norm_num) cert57
  · exact checkN_sound (by norm_num) cert58
  · exact checkN_sound (by norm_num) cert59
  · exact checkN_sound (by norm_num) cert60
  · exact checkN_sound (by norm_num) cert61
  · exact checkN_sound (by norm_num) cert62
  · exact checkN_sound (by norm_num) cert63
  · exact checkN_sound (by norm_num) cert64
  · exact checkN_sound (by norm_num) cert65
  · exact checkN_sound (by norm_num) cert66
  · exact checkN_sound (by norm_num) cert67
  · exact checkN_sound (by norm_num) cert68
  · exact checkN_sound (by norm_num) cert69
  · exact checkN_sound (by norm_num) cert70
  · exact checkN_sound (by norm_num) cert71
  · exact checkN_sound (by norm_num) cert72
  · exact checkN_sound (by norm_num) cert73
  · exact checkN_sound (by norm_num) cert74
  · exact checkN_sound (by norm_num) cert75
  · exact checkN_sound (by norm_num) cert76
  · exact checkN_sound (by norm_num) cert77
  · exact checkN_sound (by norm_num) cert78
  · exact checkN_sound (by norm_num) cert79
  · exact checkN_sound (by norm_num) cert80
  · exact checkN_sound (by norm_num) cert81
  · exact checkN_sound (by norm_num) cert82
  · exact checkN_sound (by norm_num) cert83
  · exact checkN_sound (by norm_num) cert84
  · exact checkN_sound (by norm_num) cert85
  · exact checkN_sound (by norm_num) cert86
  · exact checkN_sound (by norm_num) cert87
  · exact checkN_sound (by norm_num) cert88
  · exact checkN_sound (by norm_num) cert89
  · exact checkN_sound (by norm_num) cert90
  · exact checkN_sound (by norm_num) cert91
  · exact checkN_sound (by norm_num) cert92
  · exact checkN_sound (by norm_num) cert93
  · exact checkN_sound (by norm_num) cert94
  · exact checkN_sound (by norm_num) cert95
  · exact checkN_sound (by norm_num) cert96
  · exact checkN_sound (by norm_num) cert97
  · exact checkN_sound (by norm_num) cert98
  · exact checkN_sound (by norm_num) cert99
  · exact checkN_sound (by norm_num) cert100
  · exact checkN_sound (by norm_num) cert101
  · exact checkN_sound (by norm_num) cert102
  · exact checkN_sound (by norm_num) cert103
  · exact checkN_sound (by norm_num) cert104
  · exact checkN_sound (by norm_num) cert105
  · exact checkN_sound (by norm_num) cert106
  · exact checkN_sound (by norm_num) cert107
  · exact checkN_sound (by norm_num) cert108
  · exact checkN_sound (by norm_num) cert109
  · exact checkN_sound (by norm_num) cert110
  · exact checkN_sound (by norm_num) cert111
  · exact checkN_sound (by norm_num) cert112
  · exact checkN_sound (by norm_num) cert113
  · exact checkN_sound (by norm_num) cert114
  · exact checkN_sound (by norm_num) cert115
  · exact checkN_sound (by norm_num) cert116
  · exact checkN_sound (by norm_num) cert117
  · exact checkN_sound (by norm_num) cert118
  · exact checkN_sound (by norm_num) cert119
  · exact checkN_sound (by norm_num) cert120
  · exact checkN_sound (by norm_num) cert121
  · exact checkN_sound (by norm_num) cert122
  · exact checkN_sound (by norm_num) cert123
  · exact checkN_sound (by norm_num) cert124
  · exact checkN_sound (by norm_num) cert125
  · exact checkN_sound (by norm_num) cert126
  · exact checkN_sound (by norm_num) cert127
  · exact checkN_sound (by norm_num) cert128
  · exact checkN_sound (by norm_num) cert129
  · exact checkN_sound (by norm_num) cert130
  · exact checkN_sound (by norm_num) cert131
  · exact checkN_sound (by norm_num) cert132
  · exact checkN_sound (by norm_num) cert133
  · exact checkN_sound (by norm_num) cert134
  · exact checkN_sound (by norm_num) cert135
  · exact checkN_sound (by norm_num) cert136
  · exact checkN_sound (by norm_num) cert137
  · exact checkN_sound (by norm_num) cert138
  · exact checkN_sound (by norm_num) cert139
  · exact checkN_sound (by norm_num) cert140
  · exact checkN_sound (by norm_num) cert141
  · exact checkN_sound (by norm_num) cert142
  · exact checkN_sound (by norm_num) cert143
  · exact checkN_sound (by norm_num) cert144
  · exact checkN_sound (by norm_num) cert145
  · exact checkN_sound (by norm_num) cert146
  · exact checkN_sound (by norm_num) cert147
  · exact checkN_sound (by norm_num) cert148
  · exact checkN_sound (by norm_num) cert149
  · exact checkN_sound (by norm_num) cert150
  · exact checkN_sound (by norm_num) cert151
  · exact checkN_sound (by norm_num) cert152
  · exact checkN_sound (by norm_num) cert153
  · exact checkN_sound (by norm_num) cert154
  · exact checkN_sound (by norm_num) cert155
  · exact checkN_sound (by norm_num) cert156
  · exact checkN_sound (by norm_num) cert157
  · exact checkN_sound (by norm_num) cert158
  · exact checkN_sound (by norm_num) cert159
  · exact checkN_sound (by norm_num) cert160
  · exact checkN_sound (by norm_num) cert161
  · exact checkN_sound (by norm_num) cert162
  · exact checkN_sound (by norm_num) cert163
  · exact checkN_sound (by norm_num) cert164
  · exact checkN_sound (by norm_num) cert165
  · exact checkN_sound (by norm_num) cert166
  · exact checkN_sound (by norm_num) cert167
  · exact checkN_sound (by norm_num) cert168
  · exact checkN_sound (by norm_num) cert169
  · exact checkN_sound (by norm_num) cert170
  · exact checkN_sound (by norm_num) cert171
  · exact checkN_sound (by norm_num) cert172
  · exact checkN_sound (by norm_num) cert173
  · exact checkN_sound (by norm_num) cert174
  · exact checkN_sound (by norm_num) cert175
  · exact checkN_sound (by norm_num) cert176
  · exact checkN_sound (by norm_num) cert177
  · exact checkN_sound (by norm_num) cert178
  · exact checkN_sound (by norm_num) cert179
  · exact checkN_sound (by norm_num) cert180
  · exact checkN_sound (by norm_num) cert181
  · exact checkN_sound (by norm_num) cert182
  · exact checkN_sound (by norm_num) cert183
  · exact checkN_sound (by norm_num) cert184
  · exact checkN_sound (by norm_num) cert185
  · exact checkN_sound (by norm_num) cert186
  · exact checkN_sound (by norm_num) cert187
  · exact checkN_sound (by norm_num) cert188
  · exact checkN_sound (by norm_num) cert189
  · exact checkN_sound (by norm_num) cert190
  · exact checkN_sound (by norm_num) cert191
  · exact checkN_sound (by norm_num) cert192
  · exact checkN_sound (by norm_num) cert193
  · exact checkN_sound (by norm_num) cert194
  · exact checkN_sound (by norm_num) cert195
  · exact checkN_sound (by norm_num) cert196
  · exact checkN_sound (by norm_num) cert197
  · exact checkN_sound (by norm_num) cert198
  · exact checkN_sound (by norm_num) cert199
  · exact checkN_sound (by norm_num) cert200
  · exact checkN_sound (by norm_num) cert201
  · exact checkN_sound (by norm_num) cert202
  · exact checkN_sound (by norm_num) cert203
  · exact checkN_sound (by norm_num) cert204
  · exact checkN_sound (by norm_num) cert205
  · exact checkN_sound (by norm_num) cert206
  · exact checkN_sound (by norm_num) cert207
  · exact checkN_sound (by norm_num) cert208
  · exact checkN_sound (by norm_num) cert209
  · exact checkN_sound (by norm_num) cert210
  · exact checkN_sound (by norm_num) cert211
  · exact checkN_sound (by norm_num) cert212
  · exact checkN_sound (by norm_num) cert213
  · exact checkN_sound (by norm_num) cert214
  · exact checkN_sound (by norm_num) cert215
  · exact checkN_sound (by norm_num) cert216
  · exact checkN_sound (by norm_num) cert217
  · exact checkN_sound (by norm_num) cert218
  · exact checkN_sound (by norm_num) cert219
  · exact checkN_sound (by norm_num) cert220
  · exact checkN_sound (by norm_num) cert221
  · exact checkN_sound (by norm_num) cert222
  · exact checkN_sound (by norm_num) cert223
  · exact checkN_sound (by norm_num) cert224
  · exact checkN_sound (by norm_num) cert225
  · exact checkN_sound (by norm_num) cert226
  · exact checkN_sound (by norm_num) cert227
  · exact checkN_sound (by norm_num) cert228
  · exact checkN_sound (by norm_num) cert229
  · exact checkN_sound (by norm_num) cert230
  · exact checkN_sound (by norm_num) cert231
  · exact checkN_sound (by norm_num) cert232
  · exact checkN_sound (by norm_num) cert233
  · exact checkN_sound (by norm_num) cert234
  · exact checkN_sound (by norm_num) cert235
  · exact checkN_sound (by norm_num) cert236
  · exact checkN_sound (by norm_num) cert237
  · exact checkN_sound (by norm_num) cert238
  · exact checkN_sound (by norm_num) cert239
  · exact checkN_sound (by norm_num) cert240
  · exact checkN_sound (by norm_num) cert241
  · exact checkN_sound (by norm_num) cert242
  · exact checkN_sound (by norm_num) cert243
  · exact checkN_sound (by norm_num) cert244
  · exact checkN_sound (by norm_num) cert245
  · exact checkN_sound (by norm_num) cert246
  · exact checkN_sound (by norm_num) cert247
  · exact checkN_sound (by norm_num) cert248
  · exact checkN_sound (by norm_num) cert249
  · exact checkN_sound (by norm_num) cert250
  · exact checkN_sound (by norm_num) cert251
  · exact checkN_sound (by norm_num) cert252
  · exact checkN_sound (by norm_num) cert253
  · exact checkN_sound (by norm_num) cert254
  · exact checkN_sound (by norm_num) cert255

theorem mainStatement : MainStatement := by
  intro N hN
  rcases Nat.lt_or_ge N 256 with h | h
  · exact (finite_all N hN (by omega)).mono (fun j hj _ => by omega)
  · exact tail_noTower N h

theorem shieldTwoStatement : ShieldTwoStatement := by
  intro N hN
  rcases Nat.lt_or_ge N 52 with h | h
  · exact finite_two N hN (by omega)
  · exact (mainStatement N h).mono (fun _ _ _ => trivial)

theorem shieldOneStatement : ShieldOneStatement := by
  intro N hN
  rcases Nat.lt_or_ge N 36 with h | h
  · exact (finite_one N hN (by omega)).mono (fun j _ hj => by omega)
  · exact (shieldTwoStatement N h).mono (fun j _ hj => by omega)

end BlockTower
