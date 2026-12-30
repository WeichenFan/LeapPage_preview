import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨21, 49, [
    .bin .sub 44 69,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 70 71,
    .bin .sub 60 69,
    .bin .mul 71 73,
    .bin .add 72 74,
    .bin .mul 42 71,
    .bin .mul 58 71,
    .bin .add 76 77,
    .bin .mul 43 71,
    .bin .mul 59 71,
    .bin .add 79 80,
    .bin .sub 48 69,
    .bin .mul 71 82,
    .bin .sub 64 69,
    .bin .mul 71 84,
    .bin .add 83 85,
    .bin .mul 46 71,
    .bin .mul 62 71,
    .bin .add 87 88,
    .bin .mul 47 71,
    .bin .mul 63 71,
    .bin .add 90 91,
    .bin .sub 52 69,
    .bin .mul 71 93,
    .bin .sub 68 69,
    .bin .mul 71 95,
    .bin .add 94 96,
    .bin .mul 50 71,
    .bin .mul 66 71,
    .bin .add 98 99,
    .bin .mul 51 71,
    .bin .mul 67 71,
    .bin .add 101 102,
    .bin .sub 28 69,
    .bin .mul 71 104,
    .bin .sub 24 69,
    .bin .mul 71 106,
    .bin .add 105 107,
    .bin .mul 26 71,
    .bin .mul 22 71,
    .bin .add 109 110,
    .bin .mul 27 71,
    .bin .mul 23 71,
    .bin .add 112 113,
    .bin .sub 40 69,
    .bin .mul 71 115,
    .bin .add 72 116,
    .bin .mul 38 71,
    .bin .add 76 118,
    .bin .mul 39 71,
    .bin .add 79 120,
    .bin .sub 32 69,
    .bin .mul 71 122,
    .bin .sub 36 69,
    .bin .mul 71 124,
    .bin .add 123 125,
    .bin .mul 30 71,
    .bin .mul 34 71,
    .bin .add 127 128,
    .bin .mul 31 71,
    .bin .mul 35 71,
    .bin .add 130 131,
    .bin .sub 56 69,
    .bin .mul 71 133,
    .bin .add 94 134,
    .bin .mul 54 71,
    .bin .add 98 136,
    .bin .mul 55 71,
    .bin .add 101 138,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x4130000000000000 (1048576) 1,
    .lit 0xc0b0000000000000 (-4096) 1,
    .lit 0x40b0000000000000 (4096) 1],
  [75, 78, 81, 86, 89, 92, 97, 100, 103, 108, 111, 114, 117, 119, 121, 126, 129, 132, 135, 137, 139], [⟨.ge, 21, 140⟩, ⟨.le, 21, 141⟩, ⟨.ge, 22, 142⟩, ⟨.le, 22, 143⟩, ⟨.ge, 23, 142⟩, ⟨.le, 23, 143⟩, ⟨.ge, 24, 140⟩, ⟨.le, 24, 141⟩, ⟨.ge, 25, 140⟩, ⟨.le, 25, 141⟩, ⟨.ge, 26, 142⟩, ⟨.le, 26, 143⟩, ⟨.ge, 27, 142⟩, ⟨.le, 27, 143⟩, ⟨.ge, 28, 140⟩, ⟨.le, 28, 141⟩, ⟨.ge, 29, 140⟩, ⟨.le, 29, 141⟩, ⟨.ge, 30, 142⟩, ⟨.le, 30, 143⟩, ⟨.ge, 31, 142⟩, ⟨.le, 31, 143⟩, ⟨.ge, 32, 140⟩, ⟨.le, 32, 141⟩, ⟨.ge, 33, 140⟩, ⟨.le, 33, 141⟩, ⟨.ge, 34, 142⟩, ⟨.le, 34, 143⟩, ⟨.ge, 35, 142⟩, ⟨.le, 35, 143⟩, ⟨.ge, 36, 140⟩, ⟨.le, 36, 141⟩, ⟨.ge, 37, 140⟩, ⟨.le, 37, 141⟩, ⟨.ge, 38, 142⟩, ⟨.le, 38, 143⟩, ⟨.ge, 39, 142⟩, ⟨.le, 39, 143⟩, ⟨.ge, 40, 140⟩, ⟨.le, 40, 141⟩, ⟨.ge, 41, 140⟩, ⟨.le, 41, 141⟩, ⟨.ge, 42, 142⟩, ⟨.le, 42, 143⟩, ⟨.ge, 43, 142⟩, ⟨.le, 43, 143⟩, ⟨.ge, 44, 140⟩, ⟨.le, 44, 141⟩, ⟨.ge, 45, 140⟩, ⟨.le, 45, 141⟩, ⟨.ge, 46, 142⟩, ⟨.le, 46, 143⟩, ⟨.ge, 47, 142⟩, ⟨.le, 47, 143⟩, ⟨.ge, 48, 140⟩, ⟨.le, 48, 141⟩, ⟨.ge, 49, 140⟩, ⟨.le, 49, 141⟩, ⟨.ge, 50, 142⟩, ⟨.le, 50, 143⟩, ⟨.ge, 51, 142⟩, ⟨.le, 51, 143⟩, ⟨.ge, 52, 140⟩, ⟨.le, 52, 141⟩, ⟨.ge, 53, 140⟩, ⟨.le, 53, 141⟩, ⟨.ge, 54, 142⟩, ⟨.le, 54, 143⟩, ⟨.ge, 55, 142⟩, ⟨.le, 55, 143⟩, ⟨.ge, 56, 140⟩, ⟨.le, 56, 141⟩, ⟨.ge, 57, 140⟩, ⟨.le, 57, 141⟩, ⟨.ge, 58, 142⟩, ⟨.le, 58, 143⟩, ⟨.ge, 59, 142⟩, ⟨.le, 59, 143⟩, ⟨.ge, 60, 140⟩, ⟨.le, 60, 141⟩, ⟨.ge, 61, 140⟩, ⟨.le, 61, 141⟩, ⟨.ge, 62, 142⟩, ⟨.le, 62, 143⟩, ⟨.ge, 63, 142⟩, ⟨.le, 63, 143⟩, ⟨.ge, 64, 140⟩, ⟨.le, 64, 141⟩, ⟨.ge, 65, 140⟩, ⟨.le, 65, 141⟩, ⟨.ge, 66, 142⟩, ⟨.le, 66, 143⟩, ⟨.ge, 67, 142⟩, ⟨.le, 67, 143⟩, ⟨.ge, 68, 140⟩, ⟨.le, 68, 141⟩, ⟨.ge, 69, 140⟩, ⟨.le, 69, 141⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 419, 579, 113, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 3,
    .param64 3 4,
    .param64 4 5,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 5 1,
    .madw 7 1 168 5,
    .ldF 568 7 0,
    .ldF 567 7 8,
    .ldF 566 7 16,
    .ldF 565 7 24,
    .ldF 564 7 32,
    .ldF 563 7 40,
    .ldF 562 7 48,
    .ldF 561 7 56,
    .ldF 560 7 64,
    .ldF 559 7 72,
    .ldF 558 7 80,
    .ldF 569 7 88,
    .ldF 570 7 96,
    .ldF 571 7 104,
    .ldF 572 7 112,
    .ldF 573 7 120,
    .ldF 574 7 128,
    .ldF 575 7 136,
    .ldF 576 7 144,
    .ldF 577 7 152,
    .ldF 578 7 160,
    .cvta 30 2,
    .madw 32 1 392 30,
    .ldF 85 32 0,
    .ldF 86 32 8,
    .ldF 87 32 16,
    .ldF 88 32 24,
    .ldF 89 32 32,
    .ldF 90 32 40,
    .ldF 91 32 48,
    .ldF 92 32 56,
    .ldF 93 32 64,
    .ldF 94 32 72,
    .ldF 95 32 80,
    .ldF 96 32 88,
    .ldF 97 32 96,
    .ldF 98 32 104,
    .ldF 99 32 112,
    .ldF 100 32 120,
    .ldF 101 32 128,
    .ldF 102 32 136,
    .ldF 103 32 144,
    .ldF 104 32 152,
    .ldF 105 32 160,
    .ldF 106 32 168,
    .ldF 107 32 176,
    .ldF 108 32 184,
    .ldF 109 32 192,
    .ldF 110 32 200,
    .ldF 111 32 208,
    .ldF 112 32 216,
    .ldF 113 32 224,
    .ldF 114 32 232,
    .ldF 115 32 240,
    .ldF 116 32 248,
    .ldF 117 32 256,
    .ldF 118 32 264,
    .ldF 119 32 272,
    .ldF 120 32 280,
    .ldF 121 32 288,
    .ldF 122 32 296,
    .ldF 123 32 304,
    .ldF 124 32 312,
    .ldF 125 32 320,
    .ldF 126 32 328,
    .ldF 127 32 336,
    .ldF 128 32 344,
    .ldF 129 32 352,
    .ldF 130 32 360,
    .ldF 131 32 368,
    .ldF 132 32 376,
    .ldF 133 32 384,
    .bin .sub 134 108 133,
    .immF 337 4602678819172646912,
    .bin .mul 137 134 337,
    .bin .sub 140 124 133,
    .bin .mul 143 337 140,
    .bin .add 146 137 143,
    .bin .mul 149 106 337,
    .bin .mul 152 122 337,
    .bin .add 155 149 152,
    .bin .mul 158 107 337,
    .bin .mul 161 123 337,
    .bin .add 164 158 161,
    .bin .sub 167 112 133,
    .bin .mul 170 337 167,
    .bin .sub 173 128 133,
    .bin .mul 176 337 173,
    .bin .add 179 170 176,
    .bin .mul 182 110 337,
    .bin .mul 185 126 337,
    .bin .add 188 182 185,
    .bin .mul 191 111 337,
    .bin .mul 194 127 337,
    .bin .add 197 191 194,
    .bin .sub 200 116 133,
    .bin .mul 203 337 200,
    .bin .sub 206 132 133,
    .bin .mul 209 337 206,
    .bin .add 212 203 209,
    .bin .mul 215 114 337,
    .bin .mul 218 130 337,
    .bin .add 221 215 218,
    .bin .mul 224 115 337,
    .bin .mul 227 131 337,
    .bin .add 230 224 227,
    .bin .sub 233 92 133,
    .bin .mul 236 337 233,
    .bin .sub 239 88 133,
    .bin .mul 242 337 239,
    .bin .add 245 236 242,
    .bin .mul 248 90 337,
    .bin .mul 251 86 337,
    .bin .add 254 248 251,
    .bin .mul 257 91 337,
    .bin .mul 260 87 337,
    .bin .add 263 257 260,
    .bin .sub 266 104 133,
    .bin .mul 269 337 266,
    .bin .add 272 137 269,
    .bin .mul 275 102 337,
    .bin .add 278 149 275,
    .bin .mul 281 103 337,
    .bin .add 284 158 281,
    .bin .sub 287 96 133,
    .bin .mul 290 337 287,
    .bin .sub 293 100 133,
    .bin .mul 296 337 293,
    .bin .add 299 290 296,
    .bin .mul 302 94 337,
    .bin .mul 305 98 337,
    .bin .add 308 302 305,
    .bin .mul 311 95 337,
    .bin .mul 314 99 337,
    .bin .add 317 311 314,
    .bin .sub 320 120 133,
    .bin .mul 323 337 320,
    .bin .add 326 203 323,
    .bin .mul 329 118 337,
    .bin .add 332 215 329,
    .bin .mul 335 119 337,
    .bin .add 338 224 335,
    .immF 534 4562146422526312448,
    .bit .ge 15 85 534,
    .imm32 418 1,
    .and32 16 418 15,
    .immF 536 4697254411347427328,
    .bit .le 19 85 536,
    .and32 20 16 19,
    .immF 526 13884597651183239168,
    .bit .ge 23 86 526,
    .and32 24 20 23,
    .immF 528 4661225614328463360,
    .bit .le 27 86 528,
    .and32 28 24 27,
    .bit .ge 31 87 526,
    .and32 32 28 31,
    .bit .le 35 87 528,
    .and32 36 32 35,
    .bit .ge 39 88 534,
    .and32 40 36 39,
    .bit .le 43 88 536,
    .and32 44 40 43,
    .bit .ge 47 89 534,
    .and32 48 44 47,
    .bit .le 51 89 536,
    .and32 52 48 51,
    .bit .ge 55 90 526,
    .and32 56 52 55,
    .bit .le 59 90 528,
    .and32 60 56 59,
    .bit .ge 63 91 526,
    .and32 64 60 63,
    .bit .le 67 91 528,
    .and32 68 64 67,
    .bit .ge 71 92 534,
    .and32 72 68 71,
    .bit .le 75 92 536,
    .and32 76 72 75,
    .bit .ge 79 93 534,
    .and32 80 76 79,
    .bit .le 83 93 536,
    .and32 84 80 83,
    .bit .ge 87 94 526,
    .and32 88 84 87,
    .bit .le 91 94 528,
    .and32 92 88 91,
    .bit .ge 95 95 526,
    .and32 96 92 95,
    .bit .le 99 95 528,
    .and32 100 96 99,
    .bit .ge 103 96 534,
    .and32 104 100 103,
    .bit .le 107 96 536,
    .and32 108 104 107,
    .bit .ge 111 97 534,
    .and32 112 108 111,
    .bit .le 115 97 536,
    .and32 116 112 115,
    .bit .ge 119 98 526,
    .and32 120 116 119,
    .bit .le 123 98 528,
    .and32 124 120 123,
    .bit .ge 127 99 526,
    .and32 128 124 127,
    .bit .le 131 99 528,
    .and32 132 128 131,
    .bit .ge 135 100 534,
    .and32 136 132 135,
    .bit .le 139 100 536,
    .and32 140 136 139,
    .bit .ge 143 101 534,
    .and32 144 140 143,
    .bit .le 147 101 536,
    .and32 148 144 147,
    .bit .ge 151 102 526,
    .and32 152 148 151,
    .bit .le 155 102 528,
    .and32 156 152 155,
    .bit .ge 159 103 526,
    .and32 160 156 159,
    .bit .le 163 103 528,
    .and32 164 160 163,
    .bit .ge 167 104 534,
    .and32 168 164 167,
    .bit .le 171 104 536,
    .and32 172 168 171,
    .bit .ge 175 105 534,
    .and32 176 172 175,
    .bit .le 179 105 536,
    .and32 180 176 179,
    .bit .ge 183 106 526,
    .and32 184 180 183,
    .bit .le 187 106 528,
    .and32 188 184 187,
    .bit .ge 191 107 526,
    .and32 192 188 191,
    .bit .le 195 107 528,
    .and32 196 192 195,
    .bit .ge 199 108 534,
    .and32 200 196 199,
    .bit .le 203 108 536,
    .and32 204 200 203,
    .bit .ge 207 109 534,
    .and32 208 204 207,
    .bit .le 211 109 536,
    .and32 212 208 211,
    .bit .ge 215 110 526,
    .and32 216 212 215,
    .bit .le 219 110 528,
    .and32 220 216 219,
    .bit .ge 223 111 526,
    .and32 224 220 223,
    .bit .le 227 111 528,
    .and32 228 224 227,
    .bit .ge 231 112 534,
    .and32 232 228 231,
    .bit .le 235 112 536,
    .and32 236 232 235,
    .bit .ge 239 113 534,
    .and32 240 236 239,
    .bit .le 243 113 536,
    .and32 244 240 243,
    .bit .ge 247 114 526,
    .and32 248 244 247,
    .bit .le 251 114 528,
    .and32 252 248 251,
    .bit .ge 255 115 526,
    .and32 256 252 255,
    .bit .le 259 115 528,
    .and32 260 256 259,
    .bit .ge 263 116 534,
    .and32 264 260 263,
    .bit .le 267 116 536,
    .and32 268 264 267,
    .bit .ge 271 117 534,
    .and32 272 268 271,
    .bit .le 275 117 536,
    .and32 276 272 275,
    .bit .ge 279 118 526,
    .and32 280 276 279,
    .bit .le 283 118 528,
    .and32 284 280 283,
    .bit .ge 287 119 526,
    .and32 288 284 287,
    .bit .le 291 119 528,
    .and32 292 288 291,
    .bit .ge 295 120 534,
    .and32 296 292 295,
    .bit .le 299 120 536,
    .and32 300 296 299,
    .bit .ge 303 121 534,
    .and32 304 300 303,
    .bit .le 307 121 536,
    .and32 308 304 307,
    .bit .ge 311 122 526,
    .and32 312 308 311,
    .bit .le 315 122 528,
    .and32 316 312 315,
    .bit .ge 319 123 526,
    .and32 320 316 319,
    .bit .le 323 123 528,
    .and32 324 320 323,
    .bit .ge 327 124 534,
    .and32 328 324 327,
    .bit .le 331 124 536,
    .and32 332 328 331,
    .bit .ge 335 125 534,
    .and32 336 332 335,
    .bit .le 339 125 536,
    .and32 340 336 339,
    .bit .ge 343 126 526,
    .and32 344 340 343,
    .bit .le 347 126 528,
    .and32 348 344 347,
    .bit .ge 351 127 526,
    .and32 352 348 351,
    .bit .le 355 127 528,
    .and32 356 352 355,
    .bit .ge 359 128 534,
    .and32 360 356 359,
    .bit .le 363 128 536,
    .and32 364 360 363,
    .bit .ge 367 129 534,
    .and32 368 364 367,
    .bit .le 371 129 536,
    .and32 372 368 371,
    .bit .ge 375 130 526,
    .and32 376 372 375,
    .bit .le 379 130 528,
    .and32 380 376 379,
    .bit .ge 383 131 526,
    .and32 384 380 383,
    .bit .le 387 131 528,
    .and32 388 384 387,
    .bit .ge 391 132 534,
    .and32 392 388 391,
    .bit .le 395 132 536,
    .and32 396 392 395,
    .bit .ge 399 133 534,
    .and32 400 396 399,
    .bit .le 403 133 536,
    .and32 404 400 403,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 418 1,
    .imm32 416 0], .next⟩,
  ⟨some 3, true, [
    .and32 418 418 404,
    .add32 416 416 1,
    .setpR .lt 3 416 8,
    .movF 558 254,
    .movF 559 245,
    .movF 560 230,
    .movF 561 221,
    .movF 562 212,
    .movF 563 197,
    .movF 564 188,
    .movF 565 179,
    .movF 566 164,
    .movF 567 155,
    .movF 568 146,
    .movF 569 263,
    .movF 570 272,
    .movF 571 278,
    .movF 572 284,
    .movF 573 299,
    .movF 574 308,
    .movF 575 317,
    .movF 576 326,
    .movF 577 332,
    .movF 578 338], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 83 3,
    .madw 85 1 168 83,
    .cvta 87 4,
    .madw 89 1 4 87,
    .stF 85 0 568,
    .stF 85 8 567,
    .stF 85 16 566,
    .stF 85 24 565,
    .stF 85 32 564,
    .stF 85 40 563,
    .stF 85 48 562,
    .stF 85 56 561,
    .stF 85 64 560,
    .stF 85 72 559,
    .stF 85 80 558,
    .stF 85 88 569,
    .stF 85 96 570,
    .stF 85 104 571,
    .stF 85 112 572,
    .stF 85 120 573,
    .stF 85 128 574,
    .stF 85 136 575,
    .stF 85 144 576,
    .stF 85 152 577,
    .stF 85 160 578,
    .st32 89 0 418], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 0, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 0, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 50, 0, 51, 0, 52, 0, 53, 0, 54, 0, 55, 0, 56, 0, 57, 0, 58, 0, 59, 0, 60, 0, 61, 0, 62, 0, 63, 0, 64, 0, 65, 0, 66, 0, 67, 0, 68, 0, 69, 0, 70, 0, 71, 0, 72, 0, 73, 0, 74, 0, 75, 0, 76, 0, 77, 0, 78, 0, 79, 0, 80, 0, 81, 0, 82, 0, 83, 0, 84, 0, 85, 0, 86, 0, 87, 0, 88, 0, 89, 0, 90, 0, 91, 0, 92, 0, 93, 0, 94, 0, 95, 0, 96, 0, 97, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(254, (.val 111)), (245, (.val 108)), (230, (.val 103)), (221, (.val 100)), (212, (.val 97)), (197, (.val 92)), (188, (.val 89)), (179, (.val 86)), (164, (.val 81)), (155, (.val 78)), (146, (.val 75)), (263, (.val 114)), (272, (.val 117)), (278, (.val 119)), (284, (.val 121)), (299, (.val 126)), (308, (.val 129)), (317, (.val 132)), (326, (.val 135)), (332, (.val 137)), (338, (.val 139))], [(418, (.flg true 0)), (404, (.flg false 316912650057057350374175801343)), (416, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(568, (.val 0)), (567, (.val 1)), (566, (.val 2)), (565, (.val 3)), (564, (.val 4)), (563, (.val 5)), (562, (.val 6)), (561, (.val 7)), (560, (.val 8)), (559, (.val 9)), (558, (.val 10)), (569, (.val 11)), (570, (.val 12)), (571, (.val 13)), (572, (.val 14)), (573, (.val 15)), (574, (.val 16)), (575, (.val 17)), (576, (.val 18)), (577, (.val 19)), (578, (.val 20))], [(1, .env), (418, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u23 u39 u48 x70 x71 x72 x73 x74 x75 y0 y1 y2 y3 : ℝ)
    (ex70 : x70 = (u23 - u48))
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex72 : x72 = (x70 * x71))
    (ex73 : x73 = (u39 - u48))
    (ex74 : x74 = (x71 * x73))
    (ex75 : x75 = (x72 + x74))
    (ey0 : y0 = (x75 + u48))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u23 + u39))
    : y2 = y3 := by
  have h6 : x72 = 1/2*u23 - 1/2*u48 := by linear_combination ex72 + (x71)*ex70 + (u23 - u48)*ex71
  have h7 : x74 = 1/2*u39 - 1/2*u48 := by linear_combination ex74 + (x73)*ex71 + (1/2)*ex73
  have h8 : x75 = 1/2*u23 + 1/2*u39 - u48 := by linear_combination ex75 + h6 + h7
  have h9 : y0 = 1/2*u23 + 1/2*u39 := by linear_combination ey0 + h8
  have h10 : y2 = u23 + u39 := by linear_combination ey2 + (y1)*h9 + (1/2*u23 + 1/2*u39)*ey1
  have h11 : y2 = y3 := by linear_combination h10 - ey3
  exact h11

/-- side_z1 pressure balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) + (u 48)) * (2:ℝ)) = ((u 23) + (u 39))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 48 69 rfl rfl), ← (Graph.input wf s u 23 44 rfl rfl), ← (Graph.input wf s u 39 60 rfl rfl)]
  exact core0 (g.valR s u 44) (g.valR s u 60) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) _ (2:ℝ) _ _ (Graph.row wf s u 0 70 (.bin .sub 44 69) rfl rfl) (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 72 (.bin .mul 70 71) rfl rfl) (Graph.row wf s u 3 73 (.bin .sub 60 69) rfl rfl) (Graph.row wf s u 4 74 (.bin .mul 71 73) rfl rfl) (Graph.row wf s u 5 75 (.bin .add 72 74) rfl rfl) rfl (by norm_num) rfl rfl

theorem core1 (u21 u37 x71 x76 x77 x78 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex76 : x76 = (u21 * x71))
    (ex77 : x77 = (u37 * x71))
    (ex78 : x78 = (x76 + x77))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x78 * y0))
    (ey2 : y2 = (u21 + u37))
    : y1 = y2 := by
  have h4 : x76 = 1/2*u21 := by linear_combination ex76 + (u21)*ex71
  have h5 : x77 = 1/2*u37 := by linear_combination ex77 + (u37)*ex71
  have h6 : x78 = 1/2*u21 + 1/2*u37 := by linear_combination ex78 + h4 + h5
  have h7 : y1 = u21 + u37 := by linear_combination ey1 + (y0)*h6 + (1/2*u21 + 1/2*u37)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- side_z1 first velocity balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 1) * (2:ℝ)) = ((u 21) + (u 37))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 21 42 rfl rfl), ← (Graph.input wf s u 37 58 rfl rfl)]
  exact core1 (g.valR s u 42) (g.valR s u 58) (g.valR s u 71) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 76 (.bin .mul 42 71) rfl rfl) (Graph.row wf s u 7 77 (.bin .mul 58 71) rfl rfl) (Graph.row wf s u 8 78 (.bin .add 76 77) rfl rfl) (by norm_num) rfl rfl

theorem core2 (u22 u38 x71 x79 x80 x81 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex79 : x79 = (u22 * x71))
    (ex80 : x80 = (u38 * x71))
    (ex81 : x81 = (x79 + x80))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x81 * y0))
    (ey2 : y2 = (u22 + u38))
    : y1 = y2 := by
  have h4 : x79 = 1/2*u22 := by linear_combination ex79 + (u22)*ex71
  have h5 : x80 = 1/2*u38 := by linear_combination ex80 + (u38)*ex71
  have h6 : x81 = 1/2*u22 + 1/2*u38 := by linear_combination ex81 + h4 + h5
  have h7 : y1 = u22 + u38 := by linear_combination ey1 + (y0)*h6 + (1/2*u22 + 1/2*u38)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- side_z1 second velocity balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 2) * (2:ℝ)) = ((u 22) + (u 38))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 22 43 rfl rfl), ← (Graph.input wf s u 38 59 rfl rfl)]
  exact core2 (g.valR s u 43) (g.valR s u 59) (g.valR s u 71) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 9 79 (.bin .mul 43 71) rfl rfl) (Graph.row wf s u 10 80 (.bin .mul 59 71) rfl rfl) (Graph.row wf s u 11 81 (.bin .add 79 80) rfl rfl) (by norm_num) rfl rfl

theorem core3 (u23 u39 u48 x70 x71 x72 x73 x74 x75 x140 y0 y1 : ℝ)
    (ex70 : x70 = (u23 - u48))
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex72 : x72 = (x70 * x71))
    (ex73 : x73 = (u39 - u48))
    (ex74 : x74 = (x71 * x73))
    (ex75 : x75 = (x72 + x74))
    (ex140 : x140 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g46 : x140 ≤ u23 + ((0:ℕ):ℝ)/2^0)
    (g78 : x140 ≤ u39 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x75 + u48))
    : y0 < y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u23 := by linear_combination g46 - ex140
  have h2 : (0:ℝ) ≤ -1/1024 + u39 := by linear_combination g78 - ex140
  have h6 : x72 = 1/2*u23 - 1/2*u48 := by linear_combination ex72 + (x71)*ex70 + (u23 - u48)*ex71
  have h7 : x74 = 1/2*u39 - 1/2*u48 := by linear_combination ex74 + (x73)*ex71 + (1/2)*ex73
  have h8 : x75 = 1/2*u23 + 1/2*u39 - u48 := by linear_combination ex75 + h6 + h7
  have h9 : y1 = 1/2*u23 + 1/2*u39 := by linear_combination ey1 + h8
  have h10 : (0:ℝ) < u23 := by linear_combination h0
  have h11 : (0:ℝ) < u39 := by linear_combination h2
  have h12 : (0:ℝ) < 1/2*u23 + 1/2*u39 := by linear_combination 1/2*h10 + 1/2*h11
  have h13 : y0 < y1 := by linear_combination h12 + ey0 - h9
  exact h13

/-- side_z1 positive absolute pressure -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((n 0) + (u 48))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 48 69 rfl rfl)]
  exact core3 (g.valR s u 44) (g.valR s u 60) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 140) (0:ℝ) _ (Graph.row wf s u 0 70 (.bin .sub 44 69) rfl rfl) (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 72 (.bin .mul 70 71) rfl rfl) (Graph.row wf s u 3 73 (.bin .sub 60 69) rfl rfl) (Graph.row wf s u 4 74 (.bin .mul 71 73) rfl rfl) (Graph.row wf s u 5 75 (.bin .add 72 74) rfl rfl) (Graph.row wf s u 70 140 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 46 ⟨.ge, 44, 140⟩ rfl) (h.get 78 ⟨.ge, 60, 140⟩ rfl) (by norm_num) rfl

theorem core4 (u21 u22 u37 u38 x71 x76 x77 x78 x79 x80 x81 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex76 : x76 = (u21 * x71))
    (ex77 : x77 = (u37 * x71))
    (ex78 : x78 = (x76 + x77))
    (ex79 : x79 = (u22 * x71))
    (ex80 : x80 = (u38 * x71))
    (ex81 : x81 = (x79 + x80))
    (ey0 : y0 = (u21 - u37))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = (u22 - u38))
    (ey3 : y3 = (y2 * y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = (x78 * x78))
    (ey6 : y6 = (x81 * x81))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (y7 * y8))
    (ey10 : y10 = (y4 + y9))
    (ey11 : y11 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (u21 * u21))
    (ey13 : y13 = (u22 * u22))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u37 * u37))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (u38 * u38))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y11 * y18))
    : y10 = y19 := by
  have h8 : x76 = 1/2*u21 := by linear_combination ex76 + (u21)*ex71
  have h9 : x77 = 1/2*u37 := by linear_combination ex77 + (u37)*ex71
  have h10 : x78 = 1/2*u21 + 1/2*u37 := by linear_combination ex78 + h8 + h9
  have h11 : x79 = 1/2*u22 := by linear_combination ex79 + (u22)*ex71
  have h12 : x80 = 1/2*u38 := by linear_combination ex80 + (u38)*ex71
  have h13 : x81 = 1/2*u22 + 1/2*u38 := by linear_combination ex81 + h11 + h12
  have h14 : y1 = -2*u21*u37 + u21^(2:ℕ) + u37^(2:ℕ) := by linear_combination ey1 + (y0)*ey0 + (u21 - u37)*ey0
  have h15 : y3 = -2*u22*u38 + u22^(2:ℕ) + u38^(2:ℕ) := by linear_combination ey3 + (y2)*ey2 + (u22 - u38)*ey2
  have h16 : y4 = -2*u21*u37 + u21^(2:ℕ) - 2*u22*u38 + u22^(2:ℕ) + u37^(2:ℕ) + u38^(2:ℕ) := by linear_combination ey4 + h14 + h15
  have h17 : y5 = 1/2*u21*u37 + 1/4*u21^(2:ℕ) + 1/4*u37^(2:ℕ) := by linear_combination ey5 + (x78)*h10 + (1/2*u21 + 1/2*u37)*h10
  have h18 : y6 = 1/2*u22*u38 + 1/4*u22^(2:ℕ) + 1/4*u38^(2:ℕ) := by linear_combination ey6 + (x81)*h13 + (1/2*u22 + 1/2*u38)*h13
  have h19 : y7 = 1/2*u21*u37 + 1/4*u21^(2:ℕ) + 1/2*u22*u38 + 1/4*u22^(2:ℕ) + 1/4*u37^(2:ℕ) + 1/4*u38^(2:ℕ) := by linear_combination ey7 + h17 + h18
  have h20 : y9 = 2*u21*u37 + u21^(2:ℕ) + 2*u22*u38 + u22^(2:ℕ) + u37^(2:ℕ) + u38^(2:ℕ) := by linear_combination ey9 + (y8)*h19 + (1/2*u21*u37 + 1/4*u21^(2:ℕ) + 1/2*u22*u38 + 1/4*u22^(2:ℕ) + 1/4*u37^(2:ℕ) + 1/4*u38^(2:ℕ))*ey8
  have h21 : y14 = u21^(2:ℕ) + u22^(2:ℕ) := by linear_combination ey14 + ey12 + ey13
  have h22 : y16 = u21^(2:ℕ) + u22^(2:ℕ) + u37^(2:ℕ) := by linear_combination ey16 + h21 + ey15
  have h23 : y18 = u21^(2:ℕ) + u22^(2:ℕ) + u37^(2:ℕ) + u38^(2:ℕ) := by linear_combination ey18 + h22 + ey17
  have h24 : y10 = 2*u21^(2:ℕ) + 2*u22^(2:ℕ) + 2*u37^(2:ℕ) + 2*u38^(2:ℕ) := by linear_combination ey10 + h16 + h20
  have h25 : y19 = 2*u21^(2:ℕ) + 2*u22^(2:ℕ) + 2*u37^(2:ℕ) + 2*u38^(2:ℕ) := by linear_combination ey19 + (y18)*ey11 + (2)*h23
  have h26 : y10 = y19 := by linear_combination h24 - h25
  exact h26

/-- side_z1 squared speed balance -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((((u 21) - (u 37)) * ((u 21) - (u 37))) + (((u 22) - (u 38)) * ((u 22) - (u 38)))) + ((((n 1) * (n 1)) + ((n 2) * (n 2))) * (4:ℝ))) = ((2:ℝ) * (((((u 21) * (u 21)) + ((u 22) * (u 22))) + ((u 37) * (u 37))) + ((u 38) * (u 38))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 21 42 rfl rfl), ← (Graph.input wf s u 37 58 rfl rfl), ← (Graph.input wf s u 22 43 rfl rfl), ← (Graph.input wf s u 38 59 rfl rfl)]
  exact core4 (g.valR s u 42) (g.valR s u 43) (g.valR s u 58) (g.valR s u 59) (g.valR s u 71) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) _ _ _ _ _ _ _ _ (4:ℝ) _ _ (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 76 (.bin .mul 42 71) rfl rfl) (Graph.row wf s u 7 77 (.bin .mul 58 71) rfl rfl) (Graph.row wf s u 8 78 (.bin .add 76 77) rfl rfl) (Graph.row wf s u 9 79 (.bin .mul 43 71) rfl rfl) (Graph.row wf s u 10 80 (.bin .mul 59 71) rfl rfl) (Graph.row wf s u 11 81 (.bin .add 79 80) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (u27 u43 u48 x71 x82 x83 x84 x85 x86 y0 y1 y2 y3 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex82 : x82 = (u27 - u48))
    (ex83 : x83 = (x71 * x82))
    (ex84 : x84 = (u43 - u48))
    (ex85 : x85 = (x71 * x84))
    (ex86 : x86 = (x83 + x85))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x86 + u48))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u27 + u43))
    : y2 = y3 := by
  have h6 : x83 = 1/2*u27 - 1/2*u48 := by linear_combination ex83 + (x82)*ex71 + (1/2)*ex82
  have h7 : x85 = 1/2*u43 - 1/2*u48 := by linear_combination ex85 + (x84)*ex71 + (1/2)*ex84
  have h8 : x86 = 1/2*u27 + 1/2*u43 - u48 := by linear_combination ex86 + h6 + h7
  have h9 : y1 = 1/2*u27 + 1/2*u43 := by linear_combination ey1 + h8
  have h10 : y2 = u27 + u43 := by linear_combination ey2 + (y1)*ey0 + (2)*h9
  have h11 : y2 = y3 := by linear_combination h10 - ey3
  exact h11

/-- side_z2 pressure balance -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((n 3) + (u 48))) = ((u 27) + (u 43))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 48 69 rfl rfl), ← (Graph.input wf s u 27 48 rfl rfl), ← (Graph.input wf s u 43 64 rfl rfl)]
  exact core5 (g.valR s u 48) (g.valR s u 64) (g.valR s u 69) (g.valR s u 71) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (2:ℝ) _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 82 (.bin .sub 48 69) rfl rfl) (Graph.row wf s u 13 83 (.bin .mul 71 82) rfl rfl) (Graph.row wf s u 14 84 (.bin .sub 64 69) rfl rfl) (Graph.row wf s u 15 85 (.bin .mul 71 84) rfl rfl) (Graph.row wf s u 16 86 (.bin .add 83 85) rfl rfl) (by norm_num) rfl rfl rfl

theorem core6 (u25 u41 x71 x87 x88 x89 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex87 : x87 = (u25 * x71))
    (ex88 : x88 = (u41 * x71))
    (ex89 : x89 = (x87 + x88))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x89 * y0))
    (ey2 : y2 = (u25 + u41))
    : y1 = y2 := by
  have h4 : x87 = 1/2*u25 := by linear_combination ex87 + (u25)*ex71
  have h5 : x88 = 1/2*u41 := by linear_combination ex88 + (u41)*ex71
  have h6 : x89 = 1/2*u25 + 1/2*u41 := by linear_combination ex89 + h4 + h5
  have h7 : y1 = u25 + u41 := by linear_combination ey1 + (y0)*h6 + (1/2*u25 + 1/2*u41)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- side_z2 first velocity balance -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 4) * (2:ℝ)) = ((u 25) + (u 41))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 25 46 rfl rfl), ← (Graph.input wf s u 41 62 rfl rfl)]
  exact core6 (g.valR s u 46) (g.valR s u 62) (g.valR s u 71) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 17 87 (.bin .mul 46 71) rfl rfl) (Graph.row wf s u 18 88 (.bin .mul 62 71) rfl rfl) (Graph.row wf s u 19 89 (.bin .add 87 88) rfl rfl) (by norm_num) rfl rfl

theorem core7 (u26 u42 x71 x90 x91 x92 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex90 : x90 = (u26 * x71))
    (ex91 : x91 = (u42 * x71))
    (ex92 : x92 = (x90 + x91))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x92 * y0))
    (ey2 : y2 = (u26 + u42))
    : y1 = y2 := by
  have h4 : x90 = 1/2*u26 := by linear_combination ex90 + (u26)*ex71
  have h5 : x91 = 1/2*u42 := by linear_combination ex91 + (u42)*ex71
  have h6 : x92 = 1/2*u26 + 1/2*u42 := by linear_combination ex92 + h4 + h5
  have h7 : y1 = u26 + u42 := by linear_combination ey1 + (y0)*h6 + (1/2*u26 + 1/2*u42)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- side_z2 second velocity balance -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 5) * (2:ℝ)) = ((u 26) + (u 42))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 26 47 rfl rfl), ← (Graph.input wf s u 42 63 rfl rfl)]
  exact core7 (g.valR s u 47) (g.valR s u 63) (g.valR s u 71) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 20 90 (.bin .mul 47 71) rfl rfl) (Graph.row wf s u 21 91 (.bin .mul 63 71) rfl rfl) (Graph.row wf s u 22 92 (.bin .add 90 91) rfl rfl) (by norm_num) rfl rfl

theorem core8 (u27 u43 u48 x71 x82 x83 x84 x85 x86 x140 y0 y1 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex82 : x82 = (u27 - u48))
    (ex83 : x83 = (x71 * x82))
    (ex84 : x84 = (u43 - u48))
    (ex85 : x85 = (x71 * x84))
    (ex86 : x86 = (x83 + x85))
    (ex140 : x140 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g54 : x140 ≤ u27 + ((0:ℕ):ℝ)/2^0)
    (g86 : x140 ≤ u43 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x86 + u48))
    : y0 < y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u27 := by linear_combination g54 - ex140
  have h2 : (0:ℝ) ≤ -1/1024 + u43 := by linear_combination g86 - ex140
  have h6 : x83 = 1/2*u27 - 1/2*u48 := by linear_combination ex83 + (x82)*ex71 + (1/2)*ex82
  have h7 : x85 = 1/2*u43 - 1/2*u48 := by linear_combination ex85 + (x84)*ex71 + (1/2)*ex84
  have h8 : x86 = 1/2*u27 + 1/2*u43 - u48 := by linear_combination ex86 + h6 + h7
  have h9 : y1 = 1/2*u27 + 1/2*u43 := by linear_combination ey1 + h8
  have h10 : (0:ℝ) < u27 := by linear_combination h0
  have h11 : (0:ℝ) < u43 := by linear_combination h2
  have h12 : (0:ℝ) < 1/2*u27 + 1/2*u43 := by linear_combination 1/2*h10 + 1/2*h11
  have h13 : y0 < y1 := by linear_combination h12 + ey0 - h9
  exact h13

/-- side_z2 positive absolute pressure -/
def Fact8 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((n 3) + (u 48))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 48 69 rfl rfl)]
  exact core8 (g.valR s u 48) (g.valR s u 64) (g.valR s u 69) (g.valR s u 71) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 140) (0:ℝ) _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 82 (.bin .sub 48 69) rfl rfl) (Graph.row wf s u 13 83 (.bin .mul 71 82) rfl rfl) (Graph.row wf s u 14 84 (.bin .sub 64 69) rfl rfl) (Graph.row wf s u 15 85 (.bin .mul 71 84) rfl rfl) (Graph.row wf s u 16 86 (.bin .add 83 85) rfl rfl) (Graph.row wf s u 70 140 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 54 ⟨.ge, 48, 140⟩ rfl) (h.get 86 ⟨.ge, 64, 140⟩ rfl) (by norm_num) rfl

theorem core9 (u25 u26 u41 u42 x71 x87 x88 x89 x90 x91 x92 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex87 : x87 = (u25 * x71))
    (ex88 : x88 = (u41 * x71))
    (ex89 : x89 = (x87 + x88))
    (ex90 : x90 = (u26 * x71))
    (ex91 : x91 = (u42 * x71))
    (ex92 : x92 = (x90 + x91))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u25 - u41))
    (ey2 : y2 = (y1 * y1))
    (ey3 : y3 = (u26 - u42))
    (ey4 : y4 = (y3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x89 * x89))
    (ey7 : y7 = (x92 * x92))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (u25 * u25))
    (ey13 : y13 = (u26 * u26))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u41 * u41))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (u42 * u42))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y11 * y18))
    : y10 = y19 := by
  have h8 : x87 = 1/2*u25 := by linear_combination ex87 + (u25)*ex71
  have h9 : x88 = 1/2*u41 := by linear_combination ex88 + (u41)*ex71
  have h10 : x89 = 1/2*u25 + 1/2*u41 := by linear_combination ex89 + h8 + h9
  have h11 : x90 = 1/2*u26 := by linear_combination ex90 + (u26)*ex71
  have h12 : x91 = 1/2*u42 := by linear_combination ex91 + (u42)*ex71
  have h13 : x92 = 1/2*u26 + 1/2*u42 := by linear_combination ex92 + h11 + h12
  have h14 : y2 = -2*u25*u41 + u25^(2:ℕ) + u41^(2:ℕ) := by linear_combination ey2 + (y1)*ey1 + (u25 - u41)*ey1
  have h15 : y4 = -2*u26*u42 + u26^(2:ℕ) + u42^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (u26 - u42)*ey3
  have h16 : y5 = -2*u25*u41 + u25^(2:ℕ) - 2*u26*u42 + u26^(2:ℕ) + u41^(2:ℕ) + u42^(2:ℕ) := by linear_combination ey5 + h14 + h15
  have h17 : y6 = 1/2*u25*u41 + 1/4*u25^(2:ℕ) + 1/4*u41^(2:ℕ) := by linear_combination ey6 + (x89)*h10 + (1/2*u25 + 1/2*u41)*h10
  have h18 : y7 = 1/2*u26*u42 + 1/4*u26^(2:ℕ) + 1/4*u42^(2:ℕ) := by linear_combination ey7 + (x92)*h13 + (1/2*u26 + 1/2*u42)*h13
  have h19 : y8 = 1/2*u25*u41 + 1/4*u25^(2:ℕ) + 1/2*u26*u42 + 1/4*u26^(2:ℕ) + 1/4*u41^(2:ℕ) + 1/4*u42^(2:ℕ) := by linear_combination ey8 + h17 + h18
  have h20 : y9 = 2*u25*u41 + u25^(2:ℕ) + 2*u26*u42 + u26^(2:ℕ) + u41^(2:ℕ) + u42^(2:ℕ) := by linear_combination ey9 + (y8)*ey0 + (4)*h19
  have h21 : y14 = u25^(2:ℕ) + u26^(2:ℕ) := by linear_combination ey14 + ey12 + ey13
  have h22 : y16 = u25^(2:ℕ) + u26^(2:ℕ) + u41^(2:ℕ) := by linear_combination ey16 + h21 + ey15
  have h23 : y18 = u25^(2:ℕ) + u26^(2:ℕ) + u41^(2:ℕ) + u42^(2:ℕ) := by linear_combination ey18 + h22 + ey17
  have h24 : y10 = 2*u25^(2:ℕ) + 2*u26^(2:ℕ) + 2*u41^(2:ℕ) + 2*u42^(2:ℕ) := by linear_combination ey10 + h16 + h20
  have h25 : y19 = 2*u25^(2:ℕ) + 2*u26^(2:ℕ) + 2*u41^(2:ℕ) + 2*u42^(2:ℕ) := by linear_combination ey19 + (y18)*ey11 + (2)*h23
  have h26 : y10 = y19 := by linear_combination h24 - h25
  exact h26

/-- side_z2 squared speed balance -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((((u 25) - (u 41)) * ((u 25) - (u 41))) + (((u 26) - (u 42)) * ((u 26) - (u 42)))) + ((4:ℝ) * (((n 4) * (n 4)) + ((n 5) * (n 5))))) = ((2:ℝ) * (((((u 25) * (u 25)) + ((u 26) * (u 26))) + ((u 41) * (u 41))) + ((u 42) * (u 42))))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 25 46 rfl rfl), ← (Graph.input wf s u 41 62 rfl rfl), ← (Graph.input wf s u 26 47 rfl rfl), ← (Graph.input wf s u 42 63 rfl rfl)]
  exact core9 (g.valR s u 46) (g.valR s u 47) (g.valR s u 62) (g.valR s u 63) (g.valR s u 71) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (4:ℝ) _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 17 87 (.bin .mul 46 71) rfl rfl) (Graph.row wf s u 18 88 (.bin .mul 62 71) rfl rfl) (Graph.row wf s u 19 89 (.bin .add 87 88) rfl rfl) (Graph.row wf s u 20 90 (.bin .mul 47 71) rfl rfl) (Graph.row wf s u 21 91 (.bin .mul 63 71) rfl rfl) (Graph.row wf s u 22 92 (.bin .add 90 91) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core10 (u31 u47 u48 x71 x93 x94 x95 x96 x97 y0 y1 y2 y3 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex93 : x93 = (u31 - u48))
    (ex94 : x94 = (x71 * x93))
    (ex95 : x95 = (u47 - u48))
    (ex96 : x96 = (x71 * x95))
    (ex97 : x97 = (x94 + x96))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x97 + u48))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u31 + u47))
    : y2 = y3 := by
  have h6 : x94 = 1/2*u31 - 1/2*u48 := by linear_combination ex94 + (x93)*ex71 + (1/2)*ex93
  have h7 : x96 = 1/2*u47 - 1/2*u48 := by linear_combination ex96 + (x95)*ex71 + (1/2)*ex95
  have h8 : x97 = 1/2*u31 + 1/2*u47 - u48 := by linear_combination ex97 + h6 + h7
  have h9 : y1 = 1/2*u31 + 1/2*u47 := by linear_combination ey1 + h8
  have h10 : y2 = u31 + u47 := by linear_combination ey2 + (y1)*ey0 + (2)*h9
  have h11 : y2 = y3 := by linear_combination h10 - ey3
  exact h11

/-- side_z3 pressure balance -/
def Fact10 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((n 6) + (u 48))) = ((u 31) + (u 47))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 48 69 rfl rfl), ← (Graph.input wf s u 31 52 rfl rfl), ← (Graph.input wf s u 47 68 rfl rfl)]
  exact core10 (g.valR s u 52) (g.valR s u 68) (g.valR s u 69) (g.valR s u 71) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (2:ℝ) _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 23 93 (.bin .sub 52 69) rfl rfl) (Graph.row wf s u 24 94 (.bin .mul 71 93) rfl rfl) (Graph.row wf s u 25 95 (.bin .sub 68 69) rfl rfl) (Graph.row wf s u 26 96 (.bin .mul 71 95) rfl rfl) (Graph.row wf s u 27 97 (.bin .add 94 96) rfl rfl) (by norm_num) rfl rfl rfl

theorem core11 (u29 u45 x71 x98 x99 x100 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex98 : x98 = (u29 * x71))
    (ex99 : x99 = (u45 * x71))
    (ex100 : x100 = (x98 + x99))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x100 * y0))
    (ey2 : y2 = (u29 + u45))
    : y1 = y2 := by
  have h4 : x98 = 1/2*u29 := by linear_combination ex98 + (u29)*ex71
  have h5 : x99 = 1/2*u45 := by linear_combination ex99 + (u45)*ex71
  have h6 : x100 = 1/2*u29 + 1/2*u45 := by linear_combination ex100 + h4 + h5
  have h7 : y1 = u29 + u45 := by linear_combination ey1 + (y0)*h6 + (1/2*u29 + 1/2*u45)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- side_z3 first velocity balance -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((n 7) * (2:ℝ)) = ((u 29) + (u 45))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.input wf s u 29 50 rfl rfl), ← (Graph.input wf s u 45 66 rfl rfl)]
  exact core11 (g.valR s u 50) (g.valR s u 66) (g.valR s u 71) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 28 98 (.bin .mul 50 71) rfl rfl) (Graph.row wf s u 29 99 (.bin .mul 66 71) rfl rfl) (Graph.row wf s u 30 100 (.bin .add 98 99) rfl rfl) (by norm_num) rfl rfl

theorem core12 (u30 u46 x71 x101 x102 x103 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex101 : x101 = (u30 * x71))
    (ex102 : x102 = (u46 * x71))
    (ex103 : x103 = (x101 + x102))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x103 * y0))
    (ey2 : y2 = (u30 + u46))
    : y1 = y2 := by
  have h4 : x101 = 1/2*u30 := by linear_combination ex101 + (u30)*ex71
  have h5 : x102 = 1/2*u46 := by linear_combination ex102 + (u46)*ex71
  have h6 : x103 = 1/2*u30 + 1/2*u46 := by linear_combination ex103 + h4 + h5
  have h7 : y1 = u30 + u46 := by linear_combination ey1 + (y0)*h6 + (1/2*u30 + 1/2*u46)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- side_z3 second velocity balance -/
def Fact12 (s u n : Nat → ℝ) : Prop := ((n 8) * (2:ℝ)) = ((u 30) + (u 46))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 30 51 rfl rfl), ← (Graph.input wf s u 46 67 rfl rfl)]
  exact core12 (g.valR s u 51) (g.valR s u 67) (g.valR s u 71) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 101 (.bin .mul 51 71) rfl rfl) (Graph.row wf s u 32 102 (.bin .mul 67 71) rfl rfl) (Graph.row wf s u 33 103 (.bin .add 101 102) rfl rfl) (by norm_num) rfl rfl

theorem core13 (u31 u47 u48 x71 x93 x94 x95 x96 x97 x140 y0 y1 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex93 : x93 = (u31 - u48))
    (ex94 : x94 = (x71 * x93))
    (ex95 : x95 = (u47 - u48))
    (ex96 : x96 = (x71 * x95))
    (ex97 : x97 = (x94 + x96))
    (ex140 : x140 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g62 : x140 ≤ u31 + ((0:ℕ):ℝ)/2^0)
    (g94 : x140 ≤ u47 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x97 + u48))
    : y0 < y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u31 := by linear_combination g62 - ex140
  have h2 : (0:ℝ) ≤ -1/1024 + u47 := by linear_combination g94 - ex140
  have h6 : x94 = 1/2*u31 - 1/2*u48 := by linear_combination ex94 + (x93)*ex71 + (1/2)*ex93
  have h7 : x96 = 1/2*u47 - 1/2*u48 := by linear_combination ex96 + (x95)*ex71 + (1/2)*ex95
  have h8 : x97 = 1/2*u31 + 1/2*u47 - u48 := by linear_combination ex97 + h6 + h7
  have h9 : y1 = 1/2*u31 + 1/2*u47 := by linear_combination ey1 + h8
  have h10 : (0:ℝ) < u31 := by linear_combination h0
  have h11 : (0:ℝ) < u47 := by linear_combination h2
  have h12 : (0:ℝ) < 1/2*u31 + 1/2*u47 := by linear_combination 1/2*h10 + 1/2*h11
  have h13 : y0 < y1 := by linear_combination h12 + ey0 - h9
  exact h13

/-- side_z3 positive absolute pressure -/
def Fact13 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((n 6) + (u 48))

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.input wf s u 48 69 rfl rfl)]
  exact core13 (g.valR s u 52) (g.valR s u 68) (g.valR s u 69) (g.valR s u 71) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 140) (0:ℝ) _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 23 93 (.bin .sub 52 69) rfl rfl) (Graph.row wf s u 24 94 (.bin .mul 71 93) rfl rfl) (Graph.row wf s u 25 95 (.bin .sub 68 69) rfl rfl) (Graph.row wf s u 26 96 (.bin .mul 71 95) rfl rfl) (Graph.row wf s u 27 97 (.bin .add 94 96) rfl rfl) (Graph.row wf s u 70 140 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 62 ⟨.ge, 52, 140⟩ rfl) (h.get 94 ⟨.ge, 68, 140⟩ rfl) (by norm_num) rfl

theorem core14 (u29 u30 u45 u46 x71 x98 x99 x100 x101 x102 x103 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex98 : x98 = (u29 * x71))
    (ex99 : x99 = (u45 * x71))
    (ex100 : x100 = (x98 + x99))
    (ex101 : x101 = (u30 * x71))
    (ex102 : x102 = (u46 * x71))
    (ex103 : x103 = (x101 + x102))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u29 - u45))
    (ey2 : y2 = (y1 * y1))
    (ey3 : y3 = (u30 - u46))
    (ey4 : y4 = (y3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x100 * x100))
    (ey7 : y7 = (x103 * x103))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (u29 * u29))
    (ey13 : y13 = (u30 * u30))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u45 * u45))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (u46 * u46))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y11 * y18))
    : y10 = y19 := by
  have h8 : x98 = 1/2*u29 := by linear_combination ex98 + (u29)*ex71
  have h9 : x99 = 1/2*u45 := by linear_combination ex99 + (u45)*ex71
  have h10 : x100 = 1/2*u29 + 1/2*u45 := by linear_combination ex100 + h8 + h9
  have h11 : x101 = 1/2*u30 := by linear_combination ex101 + (u30)*ex71
  have h12 : x102 = 1/2*u46 := by linear_combination ex102 + (u46)*ex71
  have h13 : x103 = 1/2*u30 + 1/2*u46 := by linear_combination ex103 + h11 + h12
  have h14 : y2 = -2*u29*u45 + u29^(2:ℕ) + u45^(2:ℕ) := by linear_combination ey2 + (y1)*ey1 + (u29 - u45)*ey1
  have h15 : y4 = -2*u30*u46 + u30^(2:ℕ) + u46^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (u30 - u46)*ey3
  have h16 : y5 = -2*u29*u45 + u29^(2:ℕ) - 2*u30*u46 + u30^(2:ℕ) + u45^(2:ℕ) + u46^(2:ℕ) := by linear_combination ey5 + h14 + h15
  have h17 : y6 = 1/2*u29*u45 + 1/4*u29^(2:ℕ) + 1/4*u45^(2:ℕ) := by linear_combination ey6 + (x100)*h10 + (1/2*u29 + 1/2*u45)*h10
  have h18 : y7 = 1/2*u30*u46 + 1/4*u30^(2:ℕ) + 1/4*u46^(2:ℕ) := by linear_combination ey7 + (x103)*h13 + (1/2*u30 + 1/2*u46)*h13
  have h19 : y8 = 1/2*u29*u45 + 1/4*u29^(2:ℕ) + 1/2*u30*u46 + 1/4*u30^(2:ℕ) + 1/4*u45^(2:ℕ) + 1/4*u46^(2:ℕ) := by linear_combination ey8 + h17 + h18
  have h20 : y9 = 2*u29*u45 + u29^(2:ℕ) + 2*u30*u46 + u30^(2:ℕ) + u45^(2:ℕ) + u46^(2:ℕ) := by linear_combination ey9 + (y8)*ey0 + (4)*h19
  have h21 : y14 = u29^(2:ℕ) + u30^(2:ℕ) := by linear_combination ey14 + ey12 + ey13
  have h22 : y16 = u29^(2:ℕ) + u30^(2:ℕ) + u45^(2:ℕ) := by linear_combination ey16 + h21 + ey15
  have h23 : y18 = u29^(2:ℕ) + u30^(2:ℕ) + u45^(2:ℕ) + u46^(2:ℕ) := by linear_combination ey18 + h22 + ey17
  have h24 : y10 = 2*u29^(2:ℕ) + 2*u30^(2:ℕ) + 2*u45^(2:ℕ) + 2*u46^(2:ℕ) := by linear_combination ey10 + h16 + h20
  have h25 : y19 = 2*u29^(2:ℕ) + 2*u30^(2:ℕ) + 2*u45^(2:ℕ) + 2*u46^(2:ℕ) := by linear_combination ey19 + (y18)*ey11 + (2)*h23
  have h26 : y10 = y19 := by linear_combination h24 - h25
  exact h26

/-- side_z3 squared speed balance -/
def Fact14 (s u n : Nat → ℝ) : Prop := (((((u 29) - (u 45)) * ((u 29) - (u 45))) + (((u 30) - (u 46)) * ((u 30) - (u 46)))) + ((4:ℝ) * (((n 7) * (n 7)) + ((n 8) * (n 8))))) = ((2:ℝ) * (((((u 29) * (u 29)) + ((u 30) * (u 30))) + ((u 45) * (u 45))) + ((u 46) * (u 46))))

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.input wf s u 29 50 rfl rfl), ← (Graph.input wf s u 45 66 rfl rfl), ← (Graph.input wf s u 30 51 rfl rfl), ← (Graph.input wf s u 46 67 rfl rfl)]
  exact core14 (g.valR s u 50) (g.valR s u 51) (g.valR s u 66) (g.valR s u 67) (g.valR s u 71) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (4:ℝ) _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 28 98 (.bin .mul 50 71) rfl rfl) (Graph.row wf s u 29 99 (.bin .mul 66 71) rfl rfl) (Graph.row wf s u 30 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s u 31 101 (.bin .mul 51 71) rfl rfl) (Graph.row wf s u 32 102 (.bin .mul 67 71) rfl rfl) (Graph.row wf s u 33 103 (.bin .add 101 102) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core15 (u3 u7 u48 x71 x104 x105 x106 x107 x108 y0 y1 y2 y3 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex104 : x104 = (u7 - u48))
    (ex105 : x105 = (x71 * x104))
    (ex106 : x106 = (u3 - u48))
    (ex107 : x107 = (x71 * x106))
    (ex108 : x108 = (x105 + x107))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x108 + u48))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u3 + u7))
    : y2 = y3 := by
  have h6 : x105 = -1/2*u48 + 1/2*u7 := by linear_combination ex105 + (x104)*ex71 + (1/2)*ex104
  have h7 : x107 = 1/2*u3 - 1/2*u48 := by linear_combination ex107 + (x106)*ex71 + (1/2)*ex106
  have h8 : x108 = 1/2*u3 - u48 + 1/2*u7 := by linear_combination ex108 + h6 + h7
  have h9 : y1 = 1/2*u3 + 1/2*u7 := by linear_combination ey1 + h8
  have h10 : y2 = u3 + u7 := by linear_combination ey2 + (y1)*ey0 + (2)*h9
  have h11 : y2 = y3 := by linear_combination h10 - ey3
  exact h11

/-- start_r0 pressure balance -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((n 9) + (u 48))) = ((u 3) + (u 7))

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.input wf s u 48 69 rfl rfl), ← (Graph.input wf s u 3 24 rfl rfl), ← (Graph.input wf s u 7 28 rfl rfl)]
  exact core15 (g.valR s u 24) (g.valR s u 28) (g.valR s u 69) (g.valR s u 71) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (2:ℝ) _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 34 104 (.bin .sub 28 69) rfl rfl) (Graph.row wf s u 35 105 (.bin .mul 71 104) rfl rfl) (Graph.row wf s u 36 106 (.bin .sub 24 69) rfl rfl) (Graph.row wf s u 37 107 (.bin .mul 71 106) rfl rfl) (Graph.row wf s u 38 108 (.bin .add 105 107) rfl rfl) (by norm_num) rfl rfl rfl

theorem core16 (u1 u5 x71 x109 x110 x111 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex109 : x109 = (u5 * x71))
    (ex110 : x110 = (u1 * x71))
    (ex111 : x111 = (x109 + x110))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x111 * y0))
    (ey2 : y2 = (u1 + u5))
    : y1 = y2 := by
  have h4 : x109 = 1/2*u5 := by linear_combination ex109 + (u5)*ex71
  have h5 : x110 = 1/2*u1 := by linear_combination ex110 + (u1)*ex71
  have h6 : x111 = 1/2*u1 + 1/2*u5 := by linear_combination ex111 + h4 + h5
  have h7 : y1 = u1 + u5 := by linear_combination ey1 + (y0)*h6 + (1/2*u1 + 1/2*u5)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- start_r0 first velocity balance -/
def Fact16 (s u n : Nat → ℝ) : Prop := ((n 10) * (2:ℝ)) = ((u 1) + (u 5))

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.input wf s u 1 22 rfl rfl), ← (Graph.input wf s u 5 26 rfl rfl)]
  exact core16 (g.valR s u 22) (g.valR s u 26) (g.valR s u 71) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 39 109 (.bin .mul 26 71) rfl rfl) (Graph.row wf s u 40 110 (.bin .mul 22 71) rfl rfl) (Graph.row wf s u 41 111 (.bin .add 109 110) rfl rfl) (by norm_num) rfl rfl

theorem core17 (u2 u6 x71 x112 x113 x114 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex112 : x112 = (u6 * x71))
    (ex113 : x113 = (u2 * x71))
    (ex114 : x114 = (x112 + x113))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x114 * y0))
    (ey2 : y2 = (u2 + u6))
    : y1 = y2 := by
  have h4 : x112 = 1/2*u6 := by linear_combination ex112 + (u6)*ex71
  have h5 : x113 = 1/2*u2 := by linear_combination ex113 + (u2)*ex71
  have h6 : x114 = 1/2*u2 + 1/2*u6 := by linear_combination ex114 + h4 + h5
  have h7 : y1 = u2 + u6 := by linear_combination ey1 + (y0)*h6 + (1/2*u2 + 1/2*u6)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- start_r0 second velocity balance -/
def Fact17 (s u n : Nat → ℝ) : Prop := ((n 11) * (2:ℝ)) = ((u 2) + (u 6))

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.input wf s u 2 23 rfl rfl), ← (Graph.input wf s u 6 27 rfl rfl)]
  exact core17 (g.valR s u 23) (g.valR s u 27) (g.valR s u 71) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 42 112 (.bin .mul 27 71) rfl rfl) (Graph.row wf s u 43 113 (.bin .mul 23 71) rfl rfl) (Graph.row wf s u 44 114 (.bin .add 112 113) rfl rfl) (by norm_num) rfl rfl

theorem core18 (u3 u7 u48 x71 x104 x105 x106 x107 x108 x140 y0 y1 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex104 : x104 = (u7 - u48))
    (ex105 : x105 = (x71 * x104))
    (ex106 : x106 = (u3 - u48))
    (ex107 : x107 = (x71 * x106))
    (ex108 : x108 = (x105 + x107))
    (ex140 : x140 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g6 : x140 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g14 : x140 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x108 + u48))
    : y0 < y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u3 := by linear_combination g6 - ex140
  have h2 : (0:ℝ) ≤ -1/1024 + u7 := by linear_combination g14 - ex140
  have h6 : x105 = -1/2*u48 + 1/2*u7 := by linear_combination ex105 + (x104)*ex71 + (1/2)*ex104
  have h7 : x107 = 1/2*u3 - 1/2*u48 := by linear_combination ex107 + (x106)*ex71 + (1/2)*ex106
  have h8 : x108 = 1/2*u3 - u48 + 1/2*u7 := by linear_combination ex108 + h6 + h7
  have h9 : y1 = 1/2*u3 + 1/2*u7 := by linear_combination ey1 + h8
  have h10 : (0:ℝ) < u7 := by linear_combination h2
  have h11 : (0:ℝ) < u3 := by linear_combination h0
  have h12 : (0:ℝ) < 1/2*u3 + 1/2*u7 := by linear_combination 1/2*h10 + 1/2*h11
  have h13 : y0 < y1 := by linear_combination h12 + ey0 - h9
  exact h13

/-- start_r0 positive absolute pressure -/
def Fact18 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((n 9) + (u 48))

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.input wf s u 48 69 rfl rfl)]
  exact core18 (g.valR s u 24) (g.valR s u 28) (g.valR s u 69) (g.valR s u 71) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 140) (0:ℝ) _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 34 104 (.bin .sub 28 69) rfl rfl) (Graph.row wf s u 35 105 (.bin .mul 71 104) rfl rfl) (Graph.row wf s u 36 106 (.bin .sub 24 69) rfl rfl) (Graph.row wf s u 37 107 (.bin .mul 71 106) rfl rfl) (Graph.row wf s u 38 108 (.bin .add 105 107) rfl rfl) (Graph.row wf s u 70 140 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 6 ⟨.ge, 24, 140⟩ rfl) (h.get 14 ⟨.ge, 28, 140⟩ rfl) (by norm_num) rfl

theorem core19 (u1 u2 u5 u6 x71 x109 x110 x111 x112 x113 x114 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex109 : x109 = (u5 * x71))
    (ex110 : x110 = (u1 * x71))
    (ex111 : x111 = (x109 + x110))
    (ex112 : x112 = (u6 * x71))
    (ex113 : x113 = (u2 * x71))
    (ex114 : x114 = (x112 + x113))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u5 - u1))
    (ey2 : y2 = (y1 * y1))
    (ey3 : y3 = (u6 - u2))
    (ey4 : y4 = (y3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x111 * x111))
    (ey7 : y7 = (x114 * x114))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (u5 * u5))
    (ey13 : y13 = (u6 * u6))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u1 * u1))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (u2 * u2))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y11 * y18))
    : y10 = y19 := by
  have h8 : x109 = 1/2*u5 := by linear_combination ex109 + (u5)*ex71
  have h9 : x110 = 1/2*u1 := by linear_combination ex110 + (u1)*ex71
  have h10 : x111 = 1/2*u1 + 1/2*u5 := by linear_combination ex111 + h8 + h9
  have h11 : x112 = 1/2*u6 := by linear_combination ex112 + (u6)*ex71
  have h12 : x113 = 1/2*u2 := by linear_combination ex113 + (u2)*ex71
  have h13 : x114 = 1/2*u2 + 1/2*u6 := by linear_combination ex114 + h11 + h12
  have h14 : y2 = -2*u1*u5 + u1^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey2 + (y1)*ey1 + (-u1 + u5)*ey1
  have h15 : y4 = -2*u2*u6 + u2^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (-u2 + u6)*ey3
  have h16 : y5 = -2*u1*u5 + u1^(2:ℕ) - 2*u2*u6 + u2^(2:ℕ) + u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey5 + h14 + h15
  have h17 : y6 = 1/2*u1*u5 + 1/4*u1^(2:ℕ) + 1/4*u5^(2:ℕ) := by linear_combination ey6 + (x111)*h10 + (1/2*u1 + 1/2*u5)*h10
  have h18 : y7 = 1/2*u2*u6 + 1/4*u2^(2:ℕ) + 1/4*u6^(2:ℕ) := by linear_combination ey7 + (x114)*h13 + (1/2*u2 + 1/2*u6)*h13
  have h19 : y8 = 1/2*u1*u5 + 1/4*u1^(2:ℕ) + 1/2*u2*u6 + 1/4*u2^(2:ℕ) + 1/4*u5^(2:ℕ) + 1/4*u6^(2:ℕ) := by linear_combination ey8 + h17 + h18
  have h20 : y9 = 2*u1*u5 + u1^(2:ℕ) + 2*u2*u6 + u2^(2:ℕ) + u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey9 + (y8)*ey0 + (4)*h19
  have h21 : y14 = u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey14 + ey12 + ey13
  have h22 : y16 = u1^(2:ℕ) + u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey16 + h21 + ey15
  have h23 : y18 = u1^(2:ℕ) + u2^(2:ℕ) + u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey18 + h22 + ey17
  have h24 : y10 = 2*u1^(2:ℕ) + 2*u2^(2:ℕ) + 2*u5^(2:ℕ) + 2*u6^(2:ℕ) := by linear_combination ey10 + h16 + h20
  have h25 : y19 = 2*u1^(2:ℕ) + 2*u2^(2:ℕ) + 2*u5^(2:ℕ) + 2*u6^(2:ℕ) := by linear_combination ey19 + (y18)*ey11 + (2)*h23
  have h26 : y10 = y19 := by linear_combination h24 - h25
  exact h26

/-- start_r0 squared speed balance -/
def Fact19 (s u n : Nat → ℝ) : Prop := (((((u 5) - (u 1)) * ((u 5) - (u 1))) + (((u 6) - (u 2)) * ((u 6) - (u 2)))) + ((4:ℝ) * (((n 10) * (n 10)) + ((n 11) * (n 11))))) = ((2:ℝ) * (((((u 5) * (u 5)) + ((u 6) * (u 6))) + ((u 1) * (u 1))) + ((u 2) * (u 2))))

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.input wf s u 5 26 rfl rfl), ← (Graph.input wf s u 1 22 rfl rfl), ← (Graph.input wf s u 6 27 rfl rfl), ← (Graph.input wf s u 2 23 rfl rfl)]
  exact core19 (g.valR s u 22) (g.valR s u 23) (g.valR s u 26) (g.valR s u 27) (g.valR s u 71) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (4:ℝ) _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 39 109 (.bin .mul 26 71) rfl rfl) (Graph.row wf s u 40 110 (.bin .mul 22 71) rfl rfl) (Graph.row wf s u 41 111 (.bin .add 109 110) rfl rfl) (Graph.row wf s u 42 112 (.bin .mul 27 71) rfl rfl) (Graph.row wf s u 43 113 (.bin .mul 23 71) rfl rfl) (Graph.row wf s u 44 114 (.bin .add 112 113) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core20 (u19 u23 u48 x70 x71 x72 x115 x116 x117 y0 y1 y2 y3 : ℝ)
    (ex70 : x70 = (u23 - u48))
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex72 : x72 = (x70 * x71))
    (ex115 : x115 = (u19 - u48))
    (ex116 : x116 = (x71 * x115))
    (ex117 : x117 = (x72 + x116))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x117 + u48))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u19 + u23))
    : y2 = y3 := by
  have h6 : x72 = 1/2*u23 - 1/2*u48 := by linear_combination ex72 + (x71)*ex70 + (u23 - u48)*ex71
  have h7 : x116 = 1/2*u19 - 1/2*u48 := by linear_combination ex116 + (x115)*ex71 + (1/2)*ex115
  have h8 : x117 = 1/2*u19 + 1/2*u23 - u48 := by linear_combination ex117 + h6 + h7
  have h9 : y1 = 1/2*u19 + 1/2*u23 := by linear_combination ey1 + h8
  have h10 : y2 = u19 + u23 := by linear_combination ey2 + (y1)*ey0 + (2)*h9
  have h11 : y2 = y3 := by linear_combination h10 - ey3
  exact h11

/-- start_r1 pressure balance -/
def Fact20 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((n 12) + (u 48))) = ((u 19) + (u 23))

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.input wf s u 48 69 rfl rfl), ← (Graph.input wf s u 19 40 rfl rfl), ← (Graph.input wf s u 23 44 rfl rfl)]
  exact core20 (g.valR s u 40) (g.valR s u 44) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (2:ℝ) _ _ _ (Graph.row wf s u 0 70 (.bin .sub 44 69) rfl rfl) (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 72 (.bin .mul 70 71) rfl rfl) (Graph.row wf s u 45 115 (.bin .sub 40 69) rfl rfl) (Graph.row wf s u 46 116 (.bin .mul 71 115) rfl rfl) (Graph.row wf s u 47 117 (.bin .add 72 116) rfl rfl) (by norm_num) rfl rfl rfl

theorem core21 (u17 u21 x71 x76 x118 x119 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex76 : x76 = (u21 * x71))
    (ex118 : x118 = (u17 * x71))
    (ex119 : x119 = (x76 + x118))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x119 * y0))
    (ey2 : y2 = (u17 + u21))
    : y1 = y2 := by
  have h4 : x76 = 1/2*u21 := by linear_combination ex76 + (u21)*ex71
  have h5 : x118 = 1/2*u17 := by linear_combination ex118 + (u17)*ex71
  have h6 : x119 = 1/2*u17 + 1/2*u21 := by linear_combination ex119 + h4 + h5
  have h7 : y1 = u17 + u21 := by linear_combination ey1 + (y0)*h6 + (1/2*u17 + 1/2*u21)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- start_r1 first velocity balance -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((n 13) * (2:ℝ)) = ((u 17) + (u 21))

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.input wf s u 17 38 rfl rfl), ← (Graph.input wf s u 21 42 rfl rfl)]
  exact core21 (g.valR s u 38) (g.valR s u 42) (g.valR s u 71) (g.valR s u 76) (g.valR s u 118) (g.valR s u 119) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 76 (.bin .mul 42 71) rfl rfl) (Graph.row wf s u 48 118 (.bin .mul 38 71) rfl rfl) (Graph.row wf s u 49 119 (.bin .add 76 118) rfl rfl) (by norm_num) rfl rfl

theorem core22 (u18 u22 x71 x79 x120 x121 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex79 : x79 = (u22 * x71))
    (ex120 : x120 = (u18 * x71))
    (ex121 : x121 = (x79 + x120))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x121 * y0))
    (ey2 : y2 = (u18 + u22))
    : y1 = y2 := by
  have h4 : x79 = 1/2*u22 := by linear_combination ex79 + (u22)*ex71
  have h5 : x120 = 1/2*u18 := by linear_combination ex120 + (u18)*ex71
  have h6 : x121 = 1/2*u18 + 1/2*u22 := by linear_combination ex121 + h4 + h5
  have h7 : y1 = u18 + u22 := by linear_combination ey1 + (y0)*h6 + (1/2*u18 + 1/2*u22)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- start_r1 second velocity balance -/
def Fact22 (s u n : Nat → ℝ) : Prop := ((n 14) * (2:ℝ)) = ((u 18) + (u 22))

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  rw [← (Graph.input wf s u 18 39 rfl rfl), ← (Graph.input wf s u 22 43 rfl rfl)]
  exact core22 (g.valR s u 39) (g.valR s u 43) (g.valR s u 71) (g.valR s u 79) (g.valR s u 120) (g.valR s u 121) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 9 79 (.bin .mul 43 71) rfl rfl) (Graph.row wf s u 50 120 (.bin .mul 39 71) rfl rfl) (Graph.row wf s u 51 121 (.bin .add 79 120) rfl rfl) (by norm_num) rfl rfl

theorem core23 (u19 u23 u48 x70 x71 x72 x115 x116 x117 x140 y0 y1 : ℝ)
    (ex70 : x70 = (u23 - u48))
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex72 : x72 = (x70 * x71))
    (ex115 : x115 = (u19 - u48))
    (ex116 : x116 = (x71 * x115))
    (ex117 : x117 = (x72 + x116))
    (ex140 : x140 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g38 : x140 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g46 : x140 ≤ u23 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x117 + u48))
    : y0 < y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u19 := by linear_combination g38 - ex140
  have h2 : (0:ℝ) ≤ -1/1024 + u23 := by linear_combination g46 - ex140
  have h6 : x72 = 1/2*u23 - 1/2*u48 := by linear_combination ex72 + (x71)*ex70 + (u23 - u48)*ex71
  have h7 : x116 = 1/2*u19 - 1/2*u48 := by linear_combination ex116 + (x115)*ex71 + (1/2)*ex115
  have h8 : x117 = 1/2*u19 + 1/2*u23 - u48 := by linear_combination ex117 + h6 + h7
  have h9 : y1 = 1/2*u19 + 1/2*u23 := by linear_combination ey1 + h8
  have h10 : (0:ℝ) < u23 := by linear_combination h2
  have h11 : (0:ℝ) < u19 := by linear_combination h0
  have h12 : (0:ℝ) < 1/2*u19 + 1/2*u23 := by linear_combination 1/2*h10 + 1/2*h11
  have h13 : y0 < y1 := by linear_combination h12 + ey0 - h9
  exact h13

/-- start_r1 positive absolute pressure -/
def Fact23 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((n 12) + (u 48))

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.input wf s u 48 69 rfl rfl)]
  exact core23 (g.valR s u 40) (g.valR s u 44) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 140) (0:ℝ) _ (Graph.row wf s u 0 70 (.bin .sub 44 69) rfl rfl) (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 72 (.bin .mul 70 71) rfl rfl) (Graph.row wf s u 45 115 (.bin .sub 40 69) rfl rfl) (Graph.row wf s u 46 116 (.bin .mul 71 115) rfl rfl) (Graph.row wf s u 47 117 (.bin .add 72 116) rfl rfl) (Graph.row wf s u 70 140 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 38 ⟨.ge, 40, 140⟩ rfl) (h.get 46 ⟨.ge, 44, 140⟩ rfl) (by norm_num) rfl

theorem core24 (u17 u18 u21 u22 x71 x76 x79 x118 x119 x120 x121 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex76 : x76 = (u21 * x71))
    (ex79 : x79 = (u22 * x71))
    (ex118 : x118 = (u17 * x71))
    (ex119 : x119 = (x76 + x118))
    (ex120 : x120 = (u18 * x71))
    (ex121 : x121 = (x79 + x120))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u21 - u17))
    (ey2 : y2 = (y1 * y1))
    (ey3 : y3 = (u22 - u18))
    (ey4 : y4 = (y3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x119 * x119))
    (ey7 : y7 = (x121 * x121))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (u21 * u21))
    (ey13 : y13 = (u22 * u22))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u17 * u17))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (u18 * u18))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y11 * y18))
    : y10 = y19 := by
  have h8 : x76 = 1/2*u21 := by linear_combination ex76 + (u21)*ex71
  have h9 : x79 = 1/2*u22 := by linear_combination ex79 + (u22)*ex71
  have h10 : x118 = 1/2*u17 := by linear_combination ex118 + (u17)*ex71
  have h11 : x119 = 1/2*u17 + 1/2*u21 := by linear_combination ex119 + h8 + h10
  have h12 : x120 = 1/2*u18 := by linear_combination ex120 + (u18)*ex71
  have h13 : x121 = 1/2*u18 + 1/2*u22 := by linear_combination ex121 + h9 + h12
  have h14 : y2 = -2*u17*u21 + u17^(2:ℕ) + u21^(2:ℕ) := by linear_combination ey2 + (y1)*ey1 + (-u17 + u21)*ey1
  have h15 : y4 = -2*u18*u22 + u18^(2:ℕ) + u22^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (-u18 + u22)*ey3
  have h16 : y5 = -2*u17*u21 + u17^(2:ℕ) - 2*u18*u22 + u18^(2:ℕ) + u21^(2:ℕ) + u22^(2:ℕ) := by linear_combination ey5 + h14 + h15
  have h17 : y6 = 1/2*u17*u21 + 1/4*u17^(2:ℕ) + 1/4*u21^(2:ℕ) := by linear_combination ey6 + (x119)*h11 + (1/2*u17 + 1/2*u21)*h11
  have h18 : y7 = 1/2*u18*u22 + 1/4*u18^(2:ℕ) + 1/4*u22^(2:ℕ) := by linear_combination ey7 + (x121)*h13 + (1/2*u18 + 1/2*u22)*h13
  have h19 : y8 = 1/2*u17*u21 + 1/4*u17^(2:ℕ) + 1/2*u18*u22 + 1/4*u18^(2:ℕ) + 1/4*u21^(2:ℕ) + 1/4*u22^(2:ℕ) := by linear_combination ey8 + h17 + h18
  have h20 : y9 = 2*u17*u21 + u17^(2:ℕ) + 2*u18*u22 + u18^(2:ℕ) + u21^(2:ℕ) + u22^(2:ℕ) := by linear_combination ey9 + (y8)*ey0 + (4)*h19
  have h21 : y14 = u21^(2:ℕ) + u22^(2:ℕ) := by linear_combination ey14 + ey12 + ey13
  have h22 : y16 = u17^(2:ℕ) + u21^(2:ℕ) + u22^(2:ℕ) := by linear_combination ey16 + h21 + ey15
  have h23 : y18 = u17^(2:ℕ) + u18^(2:ℕ) + u21^(2:ℕ) + u22^(2:ℕ) := by linear_combination ey18 + h22 + ey17
  have h24 : y10 = 2*u17^(2:ℕ) + 2*u18^(2:ℕ) + 2*u21^(2:ℕ) + 2*u22^(2:ℕ) := by linear_combination ey10 + h16 + h20
  have h25 : y19 = 2*u17^(2:ℕ) + 2*u18^(2:ℕ) + 2*u21^(2:ℕ) + 2*u22^(2:ℕ) := by linear_combination ey19 + (y18)*ey11 + (2)*h23
  have h26 : y10 = y19 := by linear_combination h24 - h25
  exact h26

/-- start_r1 squared speed balance -/
def Fact24 (s u n : Nat → ℝ) : Prop := (((((u 21) - (u 17)) * ((u 21) - (u 17))) + (((u 22) - (u 18)) * ((u 22) - (u 18)))) + ((4:ℝ) * (((n 13) * (n 13)) + ((n 14) * (n 14))))) = ((2:ℝ) * (((((u 21) * (u 21)) + ((u 22) * (u 22))) + ((u 17) * (u 17))) + ((u 18) * (u 18))))

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact24 s u (g.stepR u s) := by
  unfold Fact24
  rw [← (Graph.input wf s u 21 42 rfl rfl), ← (Graph.input wf s u 17 38 rfl rfl), ← (Graph.input wf s u 22 43 rfl rfl), ← (Graph.input wf s u 18 39 rfl rfl)]
  exact core24 (g.valR s u 38) (g.valR s u 39) (g.valR s u 42) (g.valR s u 43) (g.valR s u 71) (g.valR s u 76) (g.valR s u 79) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (4:ℝ) _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 76 (.bin .mul 42 71) rfl rfl) (Graph.row wf s u 9 79 (.bin .mul 43 71) rfl rfl) (Graph.row wf s u 48 118 (.bin .mul 38 71) rfl rfl) (Graph.row wf s u 49 119 (.bin .add 76 118) rfl rfl) (Graph.row wf s u 50 120 (.bin .mul 39 71) rfl rfl) (Graph.row wf s u 51 121 (.bin .add 79 120) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core25 (u11 u15 u48 x71 x122 x123 x124 x125 x126 y0 y1 y2 y3 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex122 : x122 = (u11 - u48))
    (ex123 : x123 = (x71 * x122))
    (ex124 : x124 = (u15 - u48))
    (ex125 : x125 = (x71 * x124))
    (ex126 : x126 = (x123 + x125))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x126 + u48))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u11 + u15))
    : y2 = y3 := by
  have h6 : x123 = 1/2*u11 - 1/2*u48 := by linear_combination ex123 + (x122)*ex71 + (1/2)*ex122
  have h7 : x125 = 1/2*u15 - 1/2*u48 := by linear_combination ex125 + (x124)*ex71 + (1/2)*ex124
  have h8 : x126 = 1/2*u11 + 1/2*u15 - u48 := by linear_combination ex126 + h6 + h7
  have h9 : y1 = 1/2*u11 + 1/2*u15 := by linear_combination ey1 + h8
  have h10 : y2 = u11 + u15 := by linear_combination ey2 + (y1)*ey0 + (2)*h9
  have h11 : y2 = y3 := by linear_combination h10 - ey3
  exact h11

/-- stop_r0 pressure balance -/
def Fact25 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((n 15) + (u 48))) = ((u 11) + (u 15))

theorem fact25 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact25 s u (g.stepR u s) := by
  unfold Fact25
  rw [← (Graph.input wf s u 48 69 rfl rfl), ← (Graph.input wf s u 11 32 rfl rfl), ← (Graph.input wf s u 15 36 rfl rfl)]
  exact core25 (g.valR s u 32) (g.valR s u 36) (g.valR s u 69) (g.valR s u 71) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (2:ℝ) _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 52 122 (.bin .sub 32 69) rfl rfl) (Graph.row wf s u 53 123 (.bin .mul 71 122) rfl rfl) (Graph.row wf s u 54 124 (.bin .sub 36 69) rfl rfl) (Graph.row wf s u 55 125 (.bin .mul 71 124) rfl rfl) (Graph.row wf s u 56 126 (.bin .add 123 125) rfl rfl) (by norm_num) rfl rfl rfl

theorem core26 (u9 u13 x71 x127 x128 x129 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex127 : x127 = (u9 * x71))
    (ex128 : x128 = (u13 * x71))
    (ex129 : x129 = (x127 + x128))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x129 * y0))
    (ey2 : y2 = (u9 + u13))
    : y1 = y2 := by
  have h4 : x127 = 1/2*u9 := by linear_combination ex127 + (u9)*ex71
  have h5 : x128 = 1/2*u13 := by linear_combination ex128 + (u13)*ex71
  have h6 : x129 = 1/2*u13 + 1/2*u9 := by linear_combination ex129 + h4 + h5
  have h7 : y1 = u13 + u9 := by linear_combination ey1 + (y0)*h6 + (1/2*u13 + 1/2*u9)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- stop_r0 first velocity balance -/
def Fact26 (s u n : Nat → ℝ) : Prop := ((n 16) * (2:ℝ)) = ((u 9) + (u 13))

theorem fact26 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact26 s u (g.stepR u s) := by
  unfold Fact26
  rw [← (Graph.input wf s u 9 30 rfl rfl), ← (Graph.input wf s u 13 34 rfl rfl)]
  exact core26 (g.valR s u 30) (g.valR s u 34) (g.valR s u 71) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 57 127 (.bin .mul 30 71) rfl rfl) (Graph.row wf s u 58 128 (.bin .mul 34 71) rfl rfl) (Graph.row wf s u 59 129 (.bin .add 127 128) rfl rfl) (by norm_num) rfl rfl

theorem core27 (u10 u14 x71 x130 x131 x132 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex130 : x130 = (u10 * x71))
    (ex131 : x131 = (u14 * x71))
    (ex132 : x132 = (x130 + x131))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x132 * y0))
    (ey2 : y2 = (u10 + u14))
    : y1 = y2 := by
  have h4 : x130 = 1/2*u10 := by linear_combination ex130 + (u10)*ex71
  have h5 : x131 = 1/2*u14 := by linear_combination ex131 + (u14)*ex71
  have h6 : x132 = 1/2*u10 + 1/2*u14 := by linear_combination ex132 + h4 + h5
  have h7 : y1 = u10 + u14 := by linear_combination ey1 + (y0)*h6 + (1/2*u10 + 1/2*u14)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- stop_r0 second velocity balance -/
def Fact27 (s u n : Nat → ℝ) : Prop := ((n 17) * (2:ℝ)) = ((u 10) + (u 14))

theorem fact27 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact27 s u (g.stepR u s) := by
  unfold Fact27
  rw [← (Graph.input wf s u 10 31 rfl rfl), ← (Graph.input wf s u 14 35 rfl rfl)]
  exact core27 (g.valR s u 31) (g.valR s u 35) (g.valR s u 71) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 60 130 (.bin .mul 31 71) rfl rfl) (Graph.row wf s u 61 131 (.bin .mul 35 71) rfl rfl) (Graph.row wf s u 62 132 (.bin .add 130 131) rfl rfl) (by norm_num) rfl rfl

theorem core28 (u11 u15 u48 x71 x122 x123 x124 x125 x126 x140 y0 y1 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex122 : x122 = (u11 - u48))
    (ex123 : x123 = (x71 * x122))
    (ex124 : x124 = (u15 - u48))
    (ex125 : x125 = (x71 * x124))
    (ex126 : x126 = (x123 + x125))
    (ex140 : x140 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g22 : x140 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g30 : x140 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x126 + u48))
    : y0 < y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u11 := by linear_combination g22 - ex140
  have h2 : (0:ℝ) ≤ -1/1024 + u15 := by linear_combination g30 - ex140
  have h6 : x123 = 1/2*u11 - 1/2*u48 := by linear_combination ex123 + (x122)*ex71 + (1/2)*ex122
  have h7 : x125 = 1/2*u15 - 1/2*u48 := by linear_combination ex125 + (x124)*ex71 + (1/2)*ex124
  have h8 : x126 = 1/2*u11 + 1/2*u15 - u48 := by linear_combination ex126 + h6 + h7
  have h9 : y1 = 1/2*u11 + 1/2*u15 := by linear_combination ey1 + h8
  have h10 : (0:ℝ) < u11 := by linear_combination h0
  have h11 : (0:ℝ) < u15 := by linear_combination h2
  have h12 : (0:ℝ) < 1/2*u11 + 1/2*u15 := by linear_combination 1/2*h10 + 1/2*h11
  have h13 : y0 < y1 := by linear_combination h12 + ey0 - h9
  exact h13

/-- stop_r0 positive absolute pressure -/
def Fact28 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((n 15) + (u 48))

theorem fact28 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact28 s u (g.stepR u s) := by
  unfold Fact28
  rw [← (Graph.input wf s u 48 69 rfl rfl)]
  exact core28 (g.valR s u 32) (g.valR s u 36) (g.valR s u 69) (g.valR s u 71) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 140) (0:ℝ) _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 52 122 (.bin .sub 32 69) rfl rfl) (Graph.row wf s u 53 123 (.bin .mul 71 122) rfl rfl) (Graph.row wf s u 54 124 (.bin .sub 36 69) rfl rfl) (Graph.row wf s u 55 125 (.bin .mul 71 124) rfl rfl) (Graph.row wf s u 56 126 (.bin .add 123 125) rfl rfl) (Graph.row wf s u 70 140 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 22 ⟨.ge, 32, 140⟩ rfl) (h.get 30 ⟨.ge, 36, 140⟩ rfl) (by norm_num) rfl

theorem core29 (u9 u10 u13 u14 x71 x127 x128 x129 x130 x131 x132 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex127 : x127 = (u9 * x71))
    (ex128 : x128 = (u13 * x71))
    (ex129 : x129 = (x127 + x128))
    (ex130 : x130 = (u10 * x71))
    (ex131 : x131 = (u14 * x71))
    (ex132 : x132 = (x130 + x131))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u9 - u13))
    (ey2 : y2 = (y1 * y1))
    (ey3 : y3 = (u10 - u14))
    (ey4 : y4 = (y3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x129 * x129))
    (ey7 : y7 = (x132 * x132))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (u9 * u9))
    (ey13 : y13 = (u10 * u10))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u13 * u13))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (u14 * u14))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y11 * y18))
    : y10 = y19 := by
  have h8 : x127 = 1/2*u9 := by linear_combination ex127 + (u9)*ex71
  have h9 : x128 = 1/2*u13 := by linear_combination ex128 + (u13)*ex71
  have h10 : x129 = 1/2*u13 + 1/2*u9 := by linear_combination ex129 + h8 + h9
  have h11 : x130 = 1/2*u10 := by linear_combination ex130 + (u10)*ex71
  have h12 : x131 = 1/2*u14 := by linear_combination ex131 + (u14)*ex71
  have h13 : x132 = 1/2*u10 + 1/2*u14 := by linear_combination ex132 + h11 + h12
  have h14 : y2 = -2*u13*u9 + u13^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey2 + (y1)*ey1 + (-u13 + u9)*ey1
  have h15 : y4 = -2*u10*u14 + u10^(2:ℕ) + u14^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (u10 - u14)*ey3
  have h16 : y5 = -2*u10*u14 + u10^(2:ℕ) - 2*u13*u9 + u13^(2:ℕ) + u14^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey5 + h14 + h15
  have h17 : y6 = 1/2*u13*u9 + 1/4*u13^(2:ℕ) + 1/4*u9^(2:ℕ) := by linear_combination ey6 + (x129)*h10 + (1/2*u13 + 1/2*u9)*h10
  have h18 : y7 = 1/2*u10*u14 + 1/4*u10^(2:ℕ) + 1/4*u14^(2:ℕ) := by linear_combination ey7 + (x132)*h13 + (1/2*u10 + 1/2*u14)*h13
  have h19 : y8 = 1/2*u10*u14 + 1/4*u10^(2:ℕ) + 1/2*u13*u9 + 1/4*u13^(2:ℕ) + 1/4*u14^(2:ℕ) + 1/4*u9^(2:ℕ) := by linear_combination ey8 + h17 + h18
  have h20 : y9 = 2*u10*u14 + u10^(2:ℕ) + 2*u13*u9 + u13^(2:ℕ) + u14^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey9 + (y8)*ey0 + (4)*h19
  have h21 : y14 = u10^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey14 + ey12 + ey13
  have h22 : y16 = u10^(2:ℕ) + u13^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey16 + h21 + ey15
  have h23 : y18 = u10^(2:ℕ) + u13^(2:ℕ) + u14^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey18 + h22 + ey17
  have h24 : y10 = 2*u10^(2:ℕ) + 2*u13^(2:ℕ) + 2*u14^(2:ℕ) + 2*u9^(2:ℕ) := by linear_combination ey10 + h16 + h20
  have h25 : y19 = 2*u10^(2:ℕ) + 2*u13^(2:ℕ) + 2*u14^(2:ℕ) + 2*u9^(2:ℕ) := by linear_combination ey19 + (y18)*ey11 + (2)*h23
  have h26 : y10 = y19 := by linear_combination h24 - h25
  exact h26

/-- stop_r0 squared speed balance -/
def Fact29 (s u n : Nat → ℝ) : Prop := (((((u 9) - (u 13)) * ((u 9) - (u 13))) + (((u 10) - (u 14)) * ((u 10) - (u 14)))) + ((4:ℝ) * (((n 16) * (n 16)) + ((n 17) * (n 17))))) = ((2:ℝ) * (((((u 9) * (u 9)) + ((u 10) * (u 10))) + ((u 13) * (u 13))) + ((u 14) * (u 14))))

theorem fact29 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact29 s u (g.stepR u s) := by
  unfold Fact29
  rw [← (Graph.input wf s u 9 30 rfl rfl), ← (Graph.input wf s u 13 34 rfl rfl), ← (Graph.input wf s u 10 31 rfl rfl), ← (Graph.input wf s u 14 35 rfl rfl)]
  exact core29 (g.valR s u 30) (g.valR s u 31) (g.valR s u 34) (g.valR s u 35) (g.valR s u 71) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (4:ℝ) _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 57 127 (.bin .mul 30 71) rfl rfl) (Graph.row wf s u 58 128 (.bin .mul 34 71) rfl rfl) (Graph.row wf s u 59 129 (.bin .add 127 128) rfl rfl) (Graph.row wf s u 60 130 (.bin .mul 31 71) rfl rfl) (Graph.row wf s u 61 131 (.bin .mul 35 71) rfl rfl) (Graph.row wf s u 62 132 (.bin .add 130 131) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core30 (u31 u35 u48 x71 x93 x94 x133 x134 x135 y0 y1 y2 y3 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex93 : x93 = (u31 - u48))
    (ex94 : x94 = (x71 * x93))
    (ex133 : x133 = (u35 - u48))
    (ex134 : x134 = (x71 * x133))
    (ex135 : x135 = (x94 + x134))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x135 + u48))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u31 + u35))
    : y2 = y3 := by
  have h6 : x94 = 1/2*u31 - 1/2*u48 := by linear_combination ex94 + (x93)*ex71 + (1/2)*ex93
  have h7 : x134 = 1/2*u35 - 1/2*u48 := by linear_combination ex134 + (x133)*ex71 + (1/2)*ex133
  have h8 : x135 = 1/2*u31 + 1/2*u35 - u48 := by linear_combination ex135 + h6 + h7
  have h9 : y1 = 1/2*u31 + 1/2*u35 := by linear_combination ey1 + h8
  have h10 : y2 = u31 + u35 := by linear_combination ey2 + (y1)*ey0 + (2)*h9
  have h11 : y2 = y3 := by linear_combination h10 - ey3
  exact h11

/-- stop_r1 pressure balance -/
def Fact30 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((n 18) + (u 48))) = ((u 31) + (u 35))

theorem fact30 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact30 s u (g.stepR u s) := by
  unfold Fact30
  rw [← (Graph.input wf s u 48 69 rfl rfl), ← (Graph.input wf s u 31 52 rfl rfl), ← (Graph.input wf s u 35 56 rfl rfl)]
  exact core30 (g.valR s u 52) (g.valR s u 56) (g.valR s u 69) (g.valR s u 71) (g.valR s u 93) (g.valR s u 94) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (2:ℝ) _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 23 93 (.bin .sub 52 69) rfl rfl) (Graph.row wf s u 24 94 (.bin .mul 71 93) rfl rfl) (Graph.row wf s u 63 133 (.bin .sub 56 69) rfl rfl) (Graph.row wf s u 64 134 (.bin .mul 71 133) rfl rfl) (Graph.row wf s u 65 135 (.bin .add 94 134) rfl rfl) (by norm_num) rfl rfl rfl

theorem core31 (u29 u33 x71 x98 x136 x137 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex98 : x98 = (u29 * x71))
    (ex136 : x136 = (u33 * x71))
    (ex137 : x137 = (x98 + x136))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x137 * y0))
    (ey2 : y2 = (u29 + u33))
    : y1 = y2 := by
  have h4 : x98 = 1/2*u29 := by linear_combination ex98 + (u29)*ex71
  have h5 : x136 = 1/2*u33 := by linear_combination ex136 + (u33)*ex71
  have h6 : x137 = 1/2*u29 + 1/2*u33 := by linear_combination ex137 + h4 + h5
  have h7 : y1 = u29 + u33 := by linear_combination ey1 + (y0)*h6 + (1/2*u29 + 1/2*u33)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- stop_r1 first velocity balance -/
def Fact31 (s u n : Nat → ℝ) : Prop := ((n 19) * (2:ℝ)) = ((u 29) + (u 33))

theorem fact31 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact31 s u (g.stepR u s) := by
  unfold Fact31
  rw [← (Graph.input wf s u 29 50 rfl rfl), ← (Graph.input wf s u 33 54 rfl rfl)]
  exact core31 (g.valR s u 50) (g.valR s u 54) (g.valR s u 71) (g.valR s u 98) (g.valR s u 136) (g.valR s u 137) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 28 98 (.bin .mul 50 71) rfl rfl) (Graph.row wf s u 66 136 (.bin .mul 54 71) rfl rfl) (Graph.row wf s u 67 137 (.bin .add 98 136) rfl rfl) (by norm_num) rfl rfl

theorem core32 (u30 u34 x71 x101 x138 x139 y0 y1 y2 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex101 : x101 = (u30 * x71))
    (ex138 : x138 = (u34 * x71))
    (ex139 : x139 = (x101 + x138))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x139 * y0))
    (ey2 : y2 = (u30 + u34))
    : y1 = y2 := by
  have h4 : x101 = 1/2*u30 := by linear_combination ex101 + (u30)*ex71
  have h5 : x138 = 1/2*u34 := by linear_combination ex138 + (u34)*ex71
  have h6 : x139 = 1/2*u30 + 1/2*u34 := by linear_combination ex139 + h4 + h5
  have h7 : y1 = u30 + u34 := by linear_combination ey1 + (y0)*h6 + (1/2*u30 + 1/2*u34)*ey0
  have h8 : y1 = y2 := by linear_combination h7 - ey2
  exact h8

/-- stop_r1 second velocity balance -/
def Fact32 (s u n : Nat → ℝ) : Prop := ((n 20) * (2:ℝ)) = ((u 30) + (u 34))

theorem fact32 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact32 s u (g.stepR u s) := by
  unfold Fact32
  rw [← (Graph.input wf s u 30 51 rfl rfl), ← (Graph.input wf s u 34 55 rfl rfl)]
  exact core32 (g.valR s u 51) (g.valR s u 55) (g.valR s u 71) (g.valR s u 101) (g.valR s u 138) (g.valR s u 139) (2:ℝ) _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 101 (.bin .mul 51 71) rfl rfl) (Graph.row wf s u 68 138 (.bin .mul 55 71) rfl rfl) (Graph.row wf s u 69 139 (.bin .add 101 138) rfl rfl) (by norm_num) rfl rfl

theorem core33 (u31 u35 u48 x71 x93 x94 x133 x134 x135 x140 y0 y1 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex93 : x93 = (u31 - u48))
    (ex94 : x94 = (x71 * x93))
    (ex133 : x133 = (u35 - u48))
    (ex134 : x134 = (x71 * x133))
    (ex135 : x135 = (x94 + x134))
    (ex140 : x140 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g62 : x140 ≤ u31 + ((0:ℕ):ℝ)/2^0)
    (g70 : x140 ≤ u35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x135 + u48))
    : y0 < y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u31 := by linear_combination g62 - ex140
  have h2 : (0:ℝ) ≤ -1/1024 + u35 := by linear_combination g70 - ex140
  have h6 : x94 = 1/2*u31 - 1/2*u48 := by linear_combination ex94 + (x93)*ex71 + (1/2)*ex93
  have h7 : x134 = 1/2*u35 - 1/2*u48 := by linear_combination ex134 + (x133)*ex71 + (1/2)*ex133
  have h8 : x135 = 1/2*u31 + 1/2*u35 - u48 := by linear_combination ex135 + h6 + h7
  have h9 : y1 = 1/2*u31 + 1/2*u35 := by linear_combination ey1 + h8
  have h10 : (0:ℝ) < u31 := by linear_combination h0
  have h11 : (0:ℝ) < u35 := by linear_combination h2
  have h12 : (0:ℝ) < 1/2*u31 + 1/2*u35 := by linear_combination 1/2*h10 + 1/2*h11
  have h13 : y0 < y1 := by linear_combination h12 + ey0 - h9
  exact h13

/-- stop_r1 positive absolute pressure -/
def Fact33 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((n 18) + (u 48))

theorem fact33 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact33 s u (g.stepR u s) := by
  unfold Fact33
  rw [← (Graph.input wf s u 48 69 rfl rfl)]
  exact core33 (g.valR s u 52) (g.valR s u 56) (g.valR s u 69) (g.valR s u 71) (g.valR s u 93) (g.valR s u 94) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 140) (0:ℝ) _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 23 93 (.bin .sub 52 69) rfl rfl) (Graph.row wf s u 24 94 (.bin .mul 71 93) rfl rfl) (Graph.row wf s u 63 133 (.bin .sub 56 69) rfl rfl) (Graph.row wf s u 64 134 (.bin .mul 71 133) rfl rfl) (Graph.row wf s u 65 135 (.bin .add 94 134) rfl rfl) (Graph.row wf s u 70 140 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 62 ⟨.ge, 52, 140⟩ rfl) (h.get 70 ⟨.ge, 56, 140⟩ rfl) (by norm_num) rfl

theorem core34 (u29 u30 u33 u34 x71 x98 x101 x136 x137 x138 x139 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex98 : x98 = (u29 * x71))
    (ex101 : x101 = (u30 * x71))
    (ex136 : x136 = (u33 * x71))
    (ex137 : x137 = (x98 + x136))
    (ex138 : x138 = (u34 * x71))
    (ex139 : x139 = (x101 + x138))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u29 - u33))
    (ey2 : y2 = (y1 * y1))
    (ey3 : y3 = (u30 - u34))
    (ey4 : y4 = (y3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x137 * x137))
    (ey7 : y7 = (x139 * x139))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (u29 * u29))
    (ey13 : y13 = (u30 * u30))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u33 * u33))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (u34 * u34))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y11 * y18))
    : y10 = y19 := by
  have h8 : x98 = 1/2*u29 := by linear_combination ex98 + (u29)*ex71
  have h9 : x101 = 1/2*u30 := by linear_combination ex101 + (u30)*ex71
  have h10 : x136 = 1/2*u33 := by linear_combination ex136 + (u33)*ex71
  have h11 : x137 = 1/2*u29 + 1/2*u33 := by linear_combination ex137 + h8 + h10
  have h12 : x138 = 1/2*u34 := by linear_combination ex138 + (u34)*ex71
  have h13 : x139 = 1/2*u30 + 1/2*u34 := by linear_combination ex139 + h9 + h12
  have h14 : y2 = -2*u29*u33 + u29^(2:ℕ) + u33^(2:ℕ) := by linear_combination ey2 + (y1)*ey1 + (u29 - u33)*ey1
  have h15 : y4 = -2*u30*u34 + u30^(2:ℕ) + u34^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (u30 - u34)*ey3
  have h16 : y5 = -2*u29*u33 + u29^(2:ℕ) - 2*u30*u34 + u30^(2:ℕ) + u33^(2:ℕ) + u34^(2:ℕ) := by linear_combination ey5 + h14 + h15
  have h17 : y6 = 1/2*u29*u33 + 1/4*u29^(2:ℕ) + 1/4*u33^(2:ℕ) := by linear_combination ey6 + (x137)*h11 + (1/2*u29 + 1/2*u33)*h11
  have h18 : y7 = 1/2*u30*u34 + 1/4*u30^(2:ℕ) + 1/4*u34^(2:ℕ) := by linear_combination ey7 + (x139)*h13 + (1/2*u30 + 1/2*u34)*h13
  have h19 : y8 = 1/2*u29*u33 + 1/4*u29^(2:ℕ) + 1/2*u30*u34 + 1/4*u30^(2:ℕ) + 1/4*u33^(2:ℕ) + 1/4*u34^(2:ℕ) := by linear_combination ey8 + h17 + h18
  have h20 : y9 = 2*u29*u33 + u29^(2:ℕ) + 2*u30*u34 + u30^(2:ℕ) + u33^(2:ℕ) + u34^(2:ℕ) := by linear_combination ey9 + (y8)*ey0 + (4)*h19
  have h21 : y14 = u29^(2:ℕ) + u30^(2:ℕ) := by linear_combination ey14 + ey12 + ey13
  have h22 : y16 = u29^(2:ℕ) + u30^(2:ℕ) + u33^(2:ℕ) := by linear_combination ey16 + h21 + ey15
  have h23 : y18 = u29^(2:ℕ) + u30^(2:ℕ) + u33^(2:ℕ) + u34^(2:ℕ) := by linear_combination ey18 + h22 + ey17
  have h24 : y10 = 2*u29^(2:ℕ) + 2*u30^(2:ℕ) + 2*u33^(2:ℕ) + 2*u34^(2:ℕ) := by linear_combination ey10 + h16 + h20
  have h25 : y19 = 2*u29^(2:ℕ) + 2*u30^(2:ℕ) + 2*u33^(2:ℕ) + 2*u34^(2:ℕ) := by linear_combination ey19 + (y18)*ey11 + (2)*h23
  have h26 : y10 = y19 := by linear_combination h24 - h25
  exact h26

/-- stop_r1 squared speed balance -/
def Fact34 (s u n : Nat → ℝ) : Prop := (((((u 29) - (u 33)) * ((u 29) - (u 33))) + (((u 30) - (u 34)) * ((u 30) - (u 34)))) + ((4:ℝ) * (((n 19) * (n 19)) + ((n 20) * (n 20))))) = ((2:ℝ) * (((((u 29) * (u 29)) + ((u 30) * (u 30))) + ((u 33) * (u 33))) + ((u 34) * (u 34))))

theorem fact34 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact34 s u (g.stepR u s) := by
  unfold Fact34
  rw [← (Graph.input wf s u 29 50 rfl rfl), ← (Graph.input wf s u 33 54 rfl rfl), ← (Graph.input wf s u 30 51 rfl rfl), ← (Graph.input wf s u 34 55 rfl rfl)]
  exact core34 (g.valR s u 50) (g.valR s u 51) (g.valR s u 54) (g.valR s u 55) (g.valR s u 71) (g.valR s u 98) (g.valR s u 101) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (4:ℝ) _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 1 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 28 98 (.bin .mul 50 71) rfl rfl) (Graph.row wf s u 31 101 (.bin .mul 51 71) rfl rfl) (Graph.row wf s u 66 136 (.bin .mul 54 71) rfl rfl) (Graph.row wf s u 67 137 (.bin .add 98 136) rfl rfl) (Graph.row wf s u 68 138 (.bin .mul 55 71) rfl rfl) (Graph.row wf s u 69 139 (.bin .add 101 138) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    Fact8 s u (g.stepR u s) ∧
    Fact9 s u (g.stepR u s) ∧
    Fact10 s u (g.stepR u s) ∧
    Fact11 s u (g.stepR u s) ∧
    Fact12 s u (g.stepR u s) ∧
    Fact13 s u (g.stepR u s) ∧
    Fact14 s u (g.stepR u s) ∧
    Fact15 s u (g.stepR u s) ∧
    Fact16 s u (g.stepR u s) ∧
    Fact17 s u (g.stepR u s) ∧
    Fact18 s u (g.stepR u s) ∧
    Fact19 s u (g.stepR u s) ∧
    Fact20 s u (g.stepR u s) ∧
    Fact21 s u (g.stepR u s) ∧
    Fact22 s u (g.stepR u s) ∧
    Fact23 s u (g.stepR u s) ∧
    Fact24 s u (g.stepR u s) ∧
    Fact25 s u (g.stepR u s) ∧
    Fact26 s u (g.stepR u s) ∧
    Fact27 s u (g.stepR u s) ∧
    Fact28 s u (g.stepR u s) ∧
    Fact29 s u (g.stepR u s) ∧
    Fact30 s u (g.stepR u s) ∧
    Fact31 s u (g.stepR u s) ∧
    Fact32 s u (g.stepR u s) ∧
    Fact33 s u (g.stepR u s) ∧
    Fact34 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h, fact24 h, fact25 h, fact26 h, fact27 h, fact28 h, fact29 h, fact30 h, fact31 h, fact32 h, fact33 h, fact34 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 70 74])
def gStep : StepCert := ⟨100, gPlan, [(0, 3, 33), (1, 524289, 59), (2, 524289, 59), (3, 3, 33), (4, 524289, 59), (5, 524289, 59), (6, 3, 33), (7, 524289, 59), (8, 524289, 59), (9, 3, 33), (10, 524289, 59), (11, 524289, 59), (12, 3, 33), (13, 524289, 59), (14, 524289, 59), (15, 3, 33), (16, 524289, 59), (17, 524289, 59), (18, 3, 33), (19, 524289, 59), (20, 524289, 59)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 0, 0), (55, 0, 0), (56, 0, 0), (57, 0, 0), (58, 0, 0), (59, 0, 0), (60, 0, 0), (61, 0, 0), (62, 0, 0), (63, 0, 0), (64, 0, 0), (65, 0, 0), (66, 0, 0), (67, 0, 0), (68, 0, 0), (69, 0, 0), (70, 0, 0), (71, 0, 0), (72, 0, 0), (73, 0, 0), (74, 0, 0), (75, 0, 0), (76, 0, 0), (77, 0, 0), (78, 0, 0), (79, 0, 0), (80, 0, 0), (81, 0, 0), (82, 0, 0), (83, 0, 0), (84, 0, 0), (85, 0, 0), (86, 0, 0), (87, 0, 0), (88, 0, 0), (89, 0, 0), (90, 0, 0), (91, 0, 0), (92, 0, 0), (93, 0, 0), (94, 0, 0), (95, 0, 0), (96, 0, 0), (97, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59)], [], 1, [(3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59), (3, 33), (524289, 59), (524289, 59)], []⟩

theorem accepted : check g K c = true := by decide +kernel

theorem ranged : g.ranged = true := by decide +kernel

theorem oneStep : stepOk g gStep = true := by decide +kernel

theorem oneStepFits : bounds.fitsStep g gStep = true := by decide +kernel

theorem law : Verified K g Facts bounds :=
  verified_step (P := Facts) (n := bounds) accepted wf ranged facts oneStep oneStepFits rfl

#print axioms law
#eval IO.println K.text

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open LeapLib.Law.KernelIR
def stepSource : Source := ⟨21, 49, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .inp 8,
    .inp 9,
    .inp 10,
    .inp 11,
    .inp 12,
    .inp 13,
    .inp 14,
    .inp 15,
    .inp 16,
    .inp 17,
    .inp 18,
    .inp 19,
    .inp 20,
    .inp 21,
    .inp 22,
    .inp 23,
    .inp 24,
    .inp 25,
    .inp 26,
    .inp 27,
    .inp 28,
    .inp 29,
    .inp 30,
    .inp 31,
    .inp 32,
    .inp 33,
    .inp 34,
    .inp 35,
    .inp 36,
    .inp 37,
    .inp 38,
    .inp 39,
    .inp 40,
    .inp 41,
    .inp 42,
    .inp 43,
    .inp 44,
    .inp 45,
    .inp 46,
    .inp 47,
    .inp 48,
    .bin .sub 23 48,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 49 50,
    .bin .sub 39 48,
    .bin .mul 50 52,
    .bin .add 51 53,
    .bin .mul 21 50,
    .bin .mul 37 50,
    .bin .add 55 56,
    .bin .mul 22 50,
    .bin .mul 38 50,
    .bin .add 58 59,
    .bin .sub 27 48,
    .bin .mul 50 61,
    .bin .sub 43 48,
    .bin .mul 50 63,
    .bin .add 62 64,
    .bin .mul 25 50,
    .bin .mul 41 50,
    .bin .add 66 67,
    .bin .mul 26 50,
    .bin .mul 42 50,
    .bin .add 69 70,
    .bin .sub 31 48,
    .bin .mul 50 72,
    .bin .sub 47 48,
    .bin .mul 50 74,
    .bin .add 73 75,
    .bin .mul 29 50,
    .bin .mul 45 50,
    .bin .add 77 78,
    .bin .mul 30 50,
    .bin .mul 46 50,
    .bin .add 80 81,
    .bin .sub 7 48,
    .bin .mul 50 83,
    .bin .sub 3 48,
    .bin .mul 50 85,
    .bin .add 84 86,
    .bin .mul 5 50,
    .bin .mul 1 50,
    .bin .add 88 89,
    .bin .mul 6 50,
    .bin .mul 2 50,
    .bin .add 91 92,
    .bin .sub 19 48,
    .bin .mul 50 94,
    .bin .add 51 95,
    .bin .mul 17 50,
    .bin .add 55 97,
    .bin .mul 18 50,
    .bin .add 58 99,
    .bin .sub 11 48,
    .bin .mul 50 101,
    .bin .sub 15 48,
    .bin .mul 50 103,
    .bin .add 102 104,
    .bin .mul 9 50,
    .bin .mul 13 50,
    .bin .add 106 107,
    .bin .mul 10 50,
    .bin .mul 14 50,
    .bin .add 109 110,
    .bin .sub 35 48,
    .bin .mul 50 112,
    .bin .add 73 113,
    .bin .mul 33 50,
    .bin .add 77 115,
    .bin .mul 34 50,
    .bin .add 80 117,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x4130000000000000 (1048576) 1,
    .lit 0xc0b0000000000000 (-4096) 1,
    .lit 0x40b0000000000000 (4096) 1],
  [54, 57, 60, 65, 68, 71, 76, 79, 82, 87, 90, 93, 96, 98, 100, 105, 108, 111, 114, 116, 118], [⟨.ge, 0, 119⟩, ⟨.le, 0, 120⟩, ⟨.ge, 1, 121⟩, ⟨.le, 1, 122⟩, ⟨.ge, 2, 121⟩, ⟨.le, 2, 122⟩, ⟨.ge, 3, 119⟩, ⟨.le, 3, 120⟩, ⟨.ge, 4, 119⟩, ⟨.le, 4, 120⟩, ⟨.ge, 5, 121⟩, ⟨.le, 5, 122⟩, ⟨.ge, 6, 121⟩, ⟨.le, 6, 122⟩, ⟨.ge, 7, 119⟩, ⟨.le, 7, 120⟩, ⟨.ge, 8, 119⟩, ⟨.le, 8, 120⟩, ⟨.ge, 9, 121⟩, ⟨.le, 9, 122⟩, ⟨.ge, 10, 121⟩, ⟨.le, 10, 122⟩, ⟨.ge, 11, 119⟩, ⟨.le, 11, 120⟩, ⟨.ge, 12, 119⟩, ⟨.le, 12, 120⟩, ⟨.ge, 13, 121⟩, ⟨.le, 13, 122⟩, ⟨.ge, 14, 121⟩, ⟨.le, 14, 122⟩, ⟨.ge, 15, 119⟩, ⟨.le, 15, 120⟩, ⟨.ge, 16, 119⟩, ⟨.le, 16, 120⟩, ⟨.ge, 17, 121⟩, ⟨.le, 17, 122⟩, ⟨.ge, 18, 121⟩, ⟨.le, 18, 122⟩, ⟨.ge, 19, 119⟩, ⟨.le, 19, 120⟩, ⟨.ge, 20, 119⟩, ⟨.le, 20, 120⟩, ⟨.ge, 21, 121⟩, ⟨.le, 21, 122⟩, ⟨.ge, 22, 121⟩, ⟨.le, 22, 122⟩, ⟨.ge, 23, 119⟩, ⟨.le, 23, 120⟩, ⟨.ge, 24, 119⟩, ⟨.le, 24, 120⟩, ⟨.ge, 25, 121⟩, ⟨.le, 25, 122⟩, ⟨.ge, 26, 121⟩, ⟨.le, 26, 122⟩, ⟨.ge, 27, 119⟩, ⟨.le, 27, 120⟩, ⟨.ge, 28, 119⟩, ⟨.le, 28, 120⟩, ⟨.ge, 29, 121⟩, ⟨.le, 29, 122⟩, ⟨.ge, 30, 121⟩, ⟨.le, 30, 122⟩, ⟨.ge, 31, 119⟩, ⟨.le, 31, 120⟩, ⟨.ge, 32, 119⟩, ⟨.le, 32, 120⟩, ⟨.ge, 33, 121⟩, ⟨.le, 33, 122⟩, ⟨.ge, 34, 121⟩, ⟨.le, 34, 122⟩, ⟨.ge, 35, 119⟩, ⟨.le, 35, 120⟩, ⟨.ge, 36, 119⟩, ⟨.le, 36, 120⟩, ⟨.ge, 37, 121⟩, ⟨.le, 37, 122⟩, ⟨.ge, 38, 121⟩, ⟨.le, 38, 122⟩, ⟨.ge, 39, 119⟩, ⟨.le, 39, 120⟩, ⟨.ge, 40, 119⟩, ⟨.le, 40, 120⟩, ⟨.ge, 41, 121⟩, ⟨.le, 41, 122⟩, ⟨.ge, 42, 121⟩, ⟨.le, 42, 122⟩, ⟨.ge, 43, 119⟩, ⟨.le, 43, 120⟩, ⟨.ge, 44, 119⟩, ⟨.le, 44, 120⟩, ⟨.ge, 45, 121⟩, ⟨.le, 45, 122⟩, ⟨.ge, 46, 121⟩, ⟨.le, 46, 122⟩, ⟨.ge, 47, 119⟩, ⟨.le, 47, 120⟩, ⟨.ge, 48, 119⟩, ⟨.le, 48, 120⟩]⟩
def stepIds : List Nat := [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
