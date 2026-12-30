import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨7, 84, [
    .lit 0x0000000000000000 (0) 1,
    .bin .mul 7 43,
    .bin .mul 13 49,
    .bin .add 92 93,
    .bin .add 91 94,
    .bin .mul 8 44,
    .bin .mul 14 50,
    .bin .add 96 97,
    .bin .add 91 98,
    .bin .mul 9 45,
    .bin .mul 15 51,
    .bin .add 100 101,
    .bin .add 91 102,
    .bin .mul 10 46,
    .bin .mul 16 52,
    .bin .add 104 105,
    .bin .add 91 106,
    .bin .mul 11 47,
    .bin .mul 17 53,
    .bin .add 108 109,
    .bin .add 91 110,
    .bin .mul 12 48,
    .bin .mul 18 54,
    .bin .add 112 113,
    .bin .add 91 114,
    .bin .add 95 111,
    .bin .add 91 103,
    .bin .add 116 117,
    .bin .add 99 115,
    .bin .add 91 107,
    .bin .add 119 120,
    .bin .add 118 121,
    .bin .mul 7 55,
    .bin .mul 13 61,
    .bin .add 123 124,
    .bin .add 91 125,
    .bin .mul 8 56,
    .bin .mul 14 62,
    .bin .add 127 128,
    .bin .add 91 129,
    .bin .mul 9 57,
    .bin .mul 15 63,
    .bin .add 131 132,
    .bin .add 91 133,
    .bin .mul 10 58,
    .bin .mul 16 64,
    .bin .add 135 136,
    .bin .add 91 137,
    .bin .mul 11 59,
    .bin .mul 17 65,
    .bin .add 139 140,
    .bin .add 91 141,
    .bin .mul 12 60,
    .bin .mul 18 66,
    .bin .add 143 144,
    .bin .add 91 145,
    .bin .add 126 142,
    .bin .add 91 134,
    .bin .add 147 148,
    .bin .add 130 146,
    .bin .add 91 138,
    .bin .add 150 151,
    .bin .add 149 152,
    .bin .mul 7 67,
    .bin .mul 13 73,
    .bin .add 154 155,
    .bin .add 91 156,
    .bin .mul 8 68,
    .bin .mul 14 74,
    .bin .add 158 159,
    .bin .add 91 160,
    .bin .mul 9 69,
    .bin .mul 15 75,
    .bin .add 162 163,
    .bin .add 91 164,
    .bin .mul 10 70,
    .bin .mul 16 76,
    .bin .add 166 167,
    .bin .add 91 168,
    .bin .mul 11 71,
    .bin .mul 17 77,
    .bin .add 170 171,
    .bin .add 91 172,
    .bin .mul 12 72,
    .bin .mul 18 78,
    .bin .add 174 175,
    .bin .add 91 176,
    .bin .add 157 173,
    .bin .add 91 165,
    .bin .add 178 179,
    .bin .add 161 177,
    .bin .add 91 169,
    .bin .add 181 182,
    .bin .add 180 183,
    .bin .mul 19 55,
    .bin .mul 25 61,
    .bin .add 185 186,
    .bin .add 91 187,
    .bin .mul 20 56,
    .bin .mul 26 62,
    .bin .add 189 190,
    .bin .add 91 191,
    .bin .mul 21 57,
    .bin .mul 27 63,
    .bin .add 193 194,
    .bin .add 91 195,
    .bin .mul 22 58,
    .bin .mul 28 64,
    .bin .add 197 198,
    .bin .add 91 199,
    .bin .mul 23 59,
    .bin .mul 29 65,
    .bin .add 201 202,
    .bin .add 91 203,
    .bin .mul 24 60,
    .bin .mul 30 66,
    .bin .add 205 206,
    .bin .add 91 207,
    .bin .add 188 204,
    .bin .add 91 196,
    .bin .add 209 210,
    .bin .add 192 208,
    .bin .add 91 200,
    .bin .add 212 213,
    .bin .add 211 214,
    .bin .mul 19 67,
    .bin .mul 25 73,
    .bin .add 216 217,
    .bin .add 91 218,
    .bin .mul 20 68,
    .bin .mul 26 74,
    .bin .add 220 221,
    .bin .add 91 222,
    .bin .mul 21 69,
    .bin .mul 27 75,
    .bin .add 224 225,
    .bin .add 91 226,
    .bin .mul 22 70,
    .bin .mul 28 76,
    .bin .add 228 229,
    .bin .add 91 230,
    .bin .mul 23 71,
    .bin .mul 29 77,
    .bin .add 232 233,
    .bin .add 91 234,
    .bin .mul 24 72,
    .bin .mul 30 78,
    .bin .add 236 237,
    .bin .add 91 238,
    .bin .add 219 235,
    .bin .add 91 227,
    .bin .add 240 241,
    .bin .add 223 239,
    .bin .add 91 231,
    .bin .add 243 244,
    .bin .add 242 245,
    .bin .mul 31 67,
    .bin .mul 37 73,
    .bin .add 247 248,
    .bin .add 91 249,
    .bin .mul 32 68,
    .bin .mul 38 74,
    .bin .add 251 252,
    .bin .add 91 253,
    .bin .mul 33 69,
    .bin .mul 39 75,
    .bin .add 255 256,
    .bin .add 91 257,
    .bin .mul 34 70,
    .bin .mul 40 76,
    .bin .add 259 260,
    .bin .add 91 261,
    .bin .mul 35 71,
    .bin .mul 41 77,
    .bin .add 263 264,
    .bin .add 91 265,
    .bin .mul 36 72,
    .bin .mul 42 78,
    .bin .add 267 268,
    .bin .add 91 269,
    .bin .add 250 266,
    .bin .add 91 258,
    .bin .add 271 272,
    .bin .add 254 270,
    .bin .add 91 262,
    .bin .add 274 275,
    .bin .add 273 276,
    .bin .mul 7 79,
    .bin .mul 13 85,
    .bin .add 278 279,
    .bin .add 91 280,
    .bin .mul 8 80,
    .bin .mul 14 86,
    .bin .add 282 283,
    .bin .add 91 284,
    .bin .mul 9 81,
    .bin .mul 15 87,
    .bin .add 286 287,
    .bin .add 91 288,
    .bin .mul 10 82,
    .bin .mul 16 88,
    .bin .add 290 291,
    .bin .add 91 292,
    .bin .mul 11 83,
    .bin .mul 17 89,
    .bin .add 294 295,
    .bin .add 91 296,
    .bin .mul 12 84,
    .bin .mul 18 90,
    .bin .add 298 299,
    .bin .add 91 300,
    .bin .add 281 297,
    .bin .add 91 289,
    .bin .add 302 303,
    .bin .add 285 301,
    .bin .add 91 293,
    .bin .add 305 306,
    .bin .add 304 307,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1],
  [122, 153, 184, 215, 246, 277, 308], [⟨.ge, 7, 309⟩, ⟨.le, 7, 310⟩, ⟨.ge, 8, 309⟩, ⟨.le, 8, 310⟩, ⟨.ge, 9, 309⟩, ⟨.le, 9, 310⟩, ⟨.ge, 10, 309⟩, ⟨.le, 10, 310⟩, ⟨.ge, 11, 309⟩, ⟨.le, 11, 310⟩, ⟨.ge, 12, 309⟩, ⟨.le, 12, 310⟩, ⟨.ge, 13, 309⟩, ⟨.le, 13, 310⟩, ⟨.ge, 14, 309⟩, ⟨.le, 14, 310⟩, ⟨.ge, 15, 309⟩, ⟨.le, 15, 310⟩, ⟨.ge, 16, 309⟩, ⟨.le, 16, 310⟩, ⟨.ge, 17, 309⟩, ⟨.le, 17, 310⟩, ⟨.ge, 18, 309⟩, ⟨.le, 18, 310⟩, ⟨.ge, 19, 309⟩, ⟨.le, 19, 310⟩, ⟨.ge, 20, 309⟩, ⟨.le, 20, 310⟩, ⟨.ge, 21, 309⟩, ⟨.le, 21, 310⟩, ⟨.ge, 22, 309⟩, ⟨.le, 22, 310⟩, ⟨.ge, 23, 309⟩, ⟨.le, 23, 310⟩, ⟨.ge, 24, 309⟩, ⟨.le, 24, 310⟩, ⟨.ge, 25, 309⟩, ⟨.le, 25, 310⟩, ⟨.ge, 26, 309⟩, ⟨.le, 26, 310⟩, ⟨.ge, 27, 309⟩, ⟨.le, 27, 310⟩, ⟨.ge, 28, 309⟩, ⟨.le, 28, 310⟩, ⟨.ge, 29, 309⟩, ⟨.le, 29, 310⟩, ⟨.ge, 30, 309⟩, ⟨.le, 30, 310⟩, ⟨.ge, 31, 309⟩, ⟨.le, 31, 310⟩, ⟨.ge, 32, 309⟩, ⟨.le, 32, 310⟩, ⟨.ge, 33, 309⟩, ⟨.le, 33, 310⟩, ⟨.ge, 34, 309⟩, ⟨.le, 34, 310⟩, ⟨.ge, 35, 309⟩, ⟨.le, 35, 310⟩, ⟨.ge, 36, 309⟩, ⟨.le, 36, 310⟩, ⟨.ge, 37, 309⟩, ⟨.le, 37, 310⟩, ⟨.ge, 38, 309⟩, ⟨.le, 38, 310⟩, ⟨.ge, 39, 309⟩, ⟨.le, 39, 310⟩, ⟨.ge, 40, 309⟩, ⟨.le, 40, 310⟩, ⟨.ge, 41, 309⟩, ⟨.le, 41, 310⟩, ⟨.ge, 42, 309⟩, ⟨.le, 42, 310⟩, ⟨.ge, 43, 309⟩, ⟨.le, 43, 310⟩, ⟨.ge, 44, 309⟩, ⟨.le, 44, 310⟩, ⟨.ge, 45, 309⟩, ⟨.le, 45, 310⟩, ⟨.ge, 46, 309⟩, ⟨.le, 46, 310⟩, ⟨.ge, 47, 309⟩, ⟨.le, 47, 310⟩, ⟨.ge, 48, 309⟩, ⟨.le, 48, 310⟩, ⟨.ge, 49, 309⟩, ⟨.le, 49, 310⟩, ⟨.ge, 50, 309⟩, ⟨.le, 50, 310⟩, ⟨.ge, 51, 309⟩, ⟨.le, 51, 310⟩, ⟨.ge, 52, 309⟩, ⟨.le, 52, 310⟩, ⟨.ge, 53, 309⟩, ⟨.le, 53, 310⟩, ⟨.ge, 54, 309⟩, ⟨.le, 54, 310⟩, ⟨.ge, 55, 309⟩, ⟨.le, 55, 310⟩, ⟨.ge, 56, 309⟩, ⟨.le, 56, 310⟩, ⟨.ge, 57, 309⟩, ⟨.le, 57, 310⟩, ⟨.ge, 58, 309⟩, ⟨.le, 58, 310⟩, ⟨.ge, 59, 309⟩, ⟨.le, 59, 310⟩, ⟨.ge, 60, 309⟩, ⟨.le, 60, 310⟩, ⟨.ge, 61, 309⟩, ⟨.le, 61, 310⟩, ⟨.ge, 62, 309⟩, ⟨.le, 62, 310⟩, ⟨.ge, 63, 309⟩, ⟨.le, 63, 310⟩, ⟨.ge, 64, 309⟩, ⟨.le, 64, 310⟩, ⟨.ge, 65, 309⟩, ⟨.le, 65, 310⟩, ⟨.ge, 66, 309⟩, ⟨.le, 66, 310⟩, ⟨.ge, 67, 309⟩, ⟨.le, 67, 310⟩, ⟨.ge, 68, 309⟩, ⟨.le, 68, 310⟩, ⟨.ge, 69, 309⟩, ⟨.le, 69, 310⟩, ⟨.ge, 70, 309⟩, ⟨.le, 70, 310⟩, ⟨.ge, 71, 309⟩, ⟨.le, 71, 310⟩, ⟨.ge, 72, 309⟩, ⟨.le, 72, 310⟩, ⟨.ge, 73, 309⟩, ⟨.le, 73, 310⟩, ⟨.ge, 74, 309⟩, ⟨.le, 74, 310⟩, ⟨.ge, 75, 309⟩, ⟨.le, 75, 310⟩, ⟨.ge, 76, 309⟩, ⟨.le, 76, 310⟩, ⟨.ge, 77, 309⟩, ⟨.le, 77, 310⟩, ⟨.ge, 78, 309⟩, ⟨.le, 78, 310⟩, ⟨.ge, 79, 309⟩, ⟨.le, 79, 310⟩, ⟨.ge, 80, 309⟩, ⟨.le, 80, 310⟩, ⟨.ge, 81, 309⟩, ⟨.le, 81, 310⟩, ⟨.ge, 82, 309⟩, ⟨.le, 82, 310⟩, ⟨.ge, 83, 309⟩, ⟨.le, 83, 310⟩, ⟨.ge, 84, 309⟩, ⟨.le, 84, 310⟩, ⟨.ge, 85, 309⟩, ⟨.le, 85, 310⟩, ⟨.ge, 86, 309⟩, ⟨.le, 86, 310⟩, ⟨.ge, 87, 309⟩, ⟨.le, 87, 310⟩, ⟨.ge, 88, 309⟩, ⟨.le, 88, 310⟩, ⟨.ge, 89, 309⟩, ⟨.le, 89, 310⟩, ⟨.ge, 90, 309⟩, ⟨.le, 90, 310⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 702, 1114, 120, [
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
    .madw 7 1 56 5,
    .ldF 1107 7 0,
    .ldF 1108 7 8,
    .ldF 1109 7 16,
    .ldF 1110 7 24,
    .ldF 1111 7 32,
    .ldF 1112 7 40,
    .ldF 1113 7 48,
    .cvta 16 2,
    .madw 18 1 672 16,
    .ldF 29 18 0,
    .ldF 30 18 8,
    .ldF 31 18 16,
    .ldF 32 18 24,
    .ldF 33 18 32,
    .ldF 34 18 40,
    .ldF 35 18 48,
    .ldF 36 18 56,
    .ldF 37 18 64,
    .ldF 38 18 72,
    .ldF 39 18 80,
    .ldF 40 18 88,
    .ldF 41 18 96,
    .ldF 42 18 104,
    .ldF 43 18 112,
    .ldF 44 18 120,
    .ldF 45 18 128,
    .ldF 46 18 136,
    .ldF 47 18 144,
    .ldF 48 18 152,
    .ldF 49 18 160,
    .ldF 50 18 168,
    .ldF 51 18 176,
    .ldF 52 18 184,
    .ldF 53 18 192,
    .ldF 54 18 200,
    .ldF 55 18 208,
    .ldF 56 18 216,
    .ldF 57 18 224,
    .ldF 58 18 232,
    .ldF 59 18 240,
    .ldF 60 18 248,
    .ldF 61 18 256,
    .ldF 62 18 264,
    .ldF 63 18 272,
    .ldF 64 18 280,
    .ldF 65 18 288,
    .ldF 66 18 296,
    .ldF 67 18 304,
    .ldF 68 18 312,
    .ldF 69 18 320,
    .ldF 70 18 328,
    .ldF 71 18 336,
    .ldF 72 18 344,
    .ldF 73 18 352,
    .ldF 74 18 360,
    .ldF 75 18 368,
    .ldF 76 18 376,
    .ldF 77 18 384,
    .ldF 78 18 392,
    .ldF 79 18 400,
    .ldF 80 18 408,
    .ldF 81 18 416,
    .ldF 82 18 424,
    .ldF 83 18 432,
    .ldF 84 18 440,
    .ldF 85 18 448,
    .ldF 86 18 456,
    .ldF 87 18 464,
    .ldF 88 18 472,
    .ldF 89 18 480,
    .ldF 90 18 488,
    .ldF 91 18 496,
    .ldF 92 18 504,
    .ldF 93 18 512,
    .ldF 94 18 520,
    .ldF 95 18 528,
    .ldF 96 18 536,
    .ldF 97 18 544,
    .ldF 98 18 552,
    .ldF 99 18 560,
    .ldF 100 18 568,
    .ldF 101 18 576,
    .ldF 102 18 584,
    .ldF 103 18 592,
    .ldF 104 18 600,
    .ldF 105 18 608,
    .ldF 106 18 616,
    .ldF 107 18 624,
    .ldF 108 18 632,
    .ldF 109 18 640,
    .ldF 110 18 648,
    .ldF 111 18 656,
    .ldF 112 18 664,
    .bin .mul 113 29 65,
    .bin .mul 116 35 71,
    .bin .add 119 113 116,
    .immF 756 0,
    .bin .add 122 756 119,
    .bin .mul 125 30 66,
    .bin .mul 128 36 72,
    .bin .add 131 125 128,
    .bin .add 134 756 131,
    .bin .mul 137 31 67,
    .bin .mul 140 37 73,
    .bin .add 143 137 140,
    .bin .add 146 756 143,
    .bin .mul 149 32 68,
    .bin .mul 152 38 74,
    .bin .add 155 149 152,
    .bin .add 158 756 155,
    .bin .mul 161 33 69,
    .bin .mul 164 39 75,
    .bin .add 167 161 164,
    .bin .add 170 756 167,
    .bin .mul 173 34 70,
    .bin .mul 176 40 76,
    .bin .add 179 173 176,
    .bin .add 182 756 179,
    .bin .add 185 122 170,
    .bin .add 188 756 146,
    .bin .add 191 185 188,
    .bin .add 194 134 182,
    .bin .add 197 756 158,
    .bin .add 200 194 197,
    .bin .add 203 191 200,
    .bin .mul 206 29 77,
    .bin .mul 209 35 83,
    .bin .add 212 206 209,
    .bin .add 215 756 212,
    .bin .mul 218 30 78,
    .bin .mul 221 36 84,
    .bin .add 224 218 221,
    .bin .add 227 756 224,
    .bin .mul 230 31 79,
    .bin .mul 233 37 85,
    .bin .add 236 230 233,
    .bin .add 239 756 236,
    .bin .mul 242 32 80,
    .bin .mul 245 38 86,
    .bin .add 248 242 245,
    .bin .add 251 756 248,
    .bin .mul 254 33 81,
    .bin .mul 257 39 87,
    .bin .add 260 254 257,
    .bin .add 263 756 260,
    .bin .mul 266 34 82,
    .bin .mul 269 40 88,
    .bin .add 272 266 269,
    .bin .add 275 756 272,
    .bin .add 278 215 263,
    .bin .add 281 756 239,
    .bin .add 284 278 281,
    .bin .add 287 227 275,
    .bin .add 290 756 251,
    .bin .add 293 287 290,
    .bin .add 296 284 293,
    .bin .mul 299 29 89,
    .bin .mul 302 35 95,
    .bin .add 305 299 302,
    .bin .add 308 756 305,
    .bin .mul 311 30 90,
    .bin .mul 314 36 96,
    .bin .add 317 311 314,
    .bin .add 320 756 317,
    .bin .mul 323 31 91,
    .bin .mul 326 37 97,
    .bin .add 329 323 326,
    .bin .add 332 756 329,
    .bin .mul 335 32 92,
    .bin .mul 338 38 98,
    .bin .add 341 335 338,
    .bin .add 344 756 341,
    .bin .mul 347 33 93,
    .bin .mul 350 39 99,
    .bin .add 353 347 350,
    .bin .add 356 756 353,
    .bin .mul 359 34 94,
    .bin .mul 362 40 100,
    .bin .add 365 359 362,
    .bin .add 368 756 365,
    .bin .add 371 308 356,
    .bin .add 374 756 332,
    .bin .add 377 371 374,
    .bin .add 380 320 368,
    .bin .add 383 756 344,
    .bin .add 386 380 383,
    .bin .add 389 377 386,
    .bin .mul 392 41 77,
    .bin .mul 395 47 83,
    .bin .add 398 392 395,
    .bin .add 401 756 398,
    .bin .mul 404 42 78,
    .bin .mul 407 48 84,
    .bin .add 410 404 407,
    .bin .add 413 756 410,
    .bin .mul 416 43 79,
    .bin .mul 419 49 85,
    .bin .add 422 416 419,
    .bin .add 425 756 422,
    .bin .mul 428 44 80,
    .bin .mul 431 50 86,
    .bin .add 434 428 431,
    .bin .add 437 756 434,
    .bin .mul 440 45 81,
    .bin .mul 443 51 87,
    .bin .add 446 440 443,
    .bin .add 449 756 446,
    .bin .mul 452 46 82,
    .bin .mul 455 52 88,
    .bin .add 458 452 455,
    .bin .add 461 756 458,
    .bin .add 464 401 449,
    .bin .add 467 756 425,
    .bin .add 470 464 467,
    .bin .add 473 413 461,
    .bin .add 476 756 437,
    .bin .add 479 473 476,
    .bin .add 482 470 479,
    .bin .mul 485 41 89,
    .bin .mul 488 47 95,
    .bin .add 491 485 488,
    .bin .add 494 756 491,
    .bin .mul 497 42 90,
    .bin .mul 500 48 96,
    .bin .add 503 497 500,
    .bin .add 506 756 503,
    .bin .mul 509 43 91,
    .bin .mul 512 49 97,
    .bin .add 515 509 512,
    .bin .add 518 756 515,
    .bin .mul 521 44 92,
    .bin .mul 524 50 98,
    .bin .add 527 521 524,
    .bin .add 530 756 527,
    .bin .mul 533 45 93,
    .bin .mul 536 51 99,
    .bin .add 539 533 536,
    .bin .add 542 756 539,
    .bin .mul 545 46 94,
    .bin .mul 548 52 100,
    .bin .add 551 545 548,
    .bin .add 554 756 551,
    .bin .add 557 494 542,
    .bin .add 560 756 518,
    .bin .add 563 557 560,
    .bin .add 566 506 554,
    .bin .add 569 756 530,
    .bin .add 572 566 569,
    .bin .add 575 563 572,
    .bin .mul 578 53 89,
    .bin .mul 581 59 95,
    .bin .add 584 578 581,
    .bin .add 587 756 584,
    .bin .mul 590 54 90,
    .bin .mul 593 60 96,
    .bin .add 596 590 593,
    .bin .add 599 756 596,
    .bin .mul 602 55 91,
    .bin .mul 605 61 97,
    .bin .add 608 602 605,
    .bin .add 611 756 608,
    .bin .mul 614 56 92,
    .bin .mul 617 62 98,
    .bin .add 620 614 617,
    .bin .add 623 756 620,
    .bin .mul 626 57 93,
    .bin .mul 629 63 99,
    .bin .add 632 626 629,
    .bin .add 635 756 632,
    .bin .mul 638 58 94,
    .bin .mul 641 64 100,
    .bin .add 644 638 641,
    .bin .add 647 756 644,
    .bin .add 650 587 635,
    .bin .add 653 756 611,
    .bin .add 656 650 653,
    .bin .add 659 599 647,
    .bin .add 662 756 623,
    .bin .add 665 659 662,
    .bin .add 668 656 665,
    .bin .mul 671 29 101,
    .bin .mul 674 35 107,
    .bin .add 677 671 674,
    .bin .add 680 756 677,
    .bin .mul 683 30 102,
    .bin .mul 686 36 108,
    .bin .add 689 683 686,
    .bin .add 692 756 689,
    .bin .mul 695 31 103,
    .bin .mul 698 37 109,
    .bin .add 701 695 698,
    .bin .add 704 756 701,
    .bin .mul 707 32 104,
    .bin .mul 710 38 110,
    .bin .add 713 707 710,
    .bin .add 716 756 713,
    .bin .mul 719 33 105,
    .bin .mul 722 39 111,
    .bin .add 725 719 722,
    .bin .add 728 756 725,
    .bin .mul 731 34 106,
    .bin .mul 734 40 112,
    .bin .add 737 731 734,
    .bin .add 740 756 737,
    .bin .add 743 680 728,
    .bin .add 746 756 704,
    .bin .add 749 743 746,
    .bin .add 752 692 740,
    .bin .add 755 756 716,
    .bin .add 758 752 755,
    .bin .add 761 749 758,
    .immF 1097 13839561654909534208,
    .bit .ge 15 29 1097,
    .imm32 701 1,
    .and32 16 701 15,
    .immF 1099 4616189618054758400,
    .bit .le 19 29 1099,
    .and32 20 16 19,
    .bit .ge 23 30 1097,
    .and32 24 20 23,
    .bit .le 27 30 1099,
    .and32 28 24 27,
    .bit .ge 31 31 1097,
    .and32 32 28 31,
    .bit .le 35 31 1099,
    .and32 36 32 35,
    .bit .ge 39 32 1097,
    .and32 40 36 39,
    .bit .le 43 32 1099,
    .and32 44 40 43,
    .bit .ge 47 33 1097,
    .and32 48 44 47,
    .bit .le 51 33 1099,
    .and32 52 48 51,
    .bit .ge 55 34 1097,
    .and32 56 52 55,
    .bit .le 59 34 1099,
    .and32 60 56 59,
    .bit .ge 63 35 1097,
    .and32 64 60 63,
    .bit .le 67 35 1099,
    .and32 68 64 67,
    .bit .ge 71 36 1097,
    .and32 72 68 71,
    .bit .le 75 36 1099,
    .and32 76 72 75,
    .bit .ge 79 37 1097,
    .and32 80 76 79,
    .bit .le 83 37 1099,
    .and32 84 80 83,
    .bit .ge 87 38 1097,
    .and32 88 84 87,
    .bit .le 91 38 1099,
    .and32 92 88 91,
    .bit .ge 95 39 1097,
    .and32 96 92 95,
    .bit .le 99 39 1099,
    .and32 100 96 99,
    .bit .ge 103 40 1097,
    .and32 104 100 103,
    .bit .le 107 40 1099,
    .and32 108 104 107,
    .bit .ge 111 41 1097,
    .and32 112 108 111,
    .bit .le 115 41 1099,
    .and32 116 112 115,
    .bit .ge 119 42 1097,
    .and32 120 116 119,
    .bit .le 123 42 1099,
    .and32 124 120 123,
    .bit .ge 127 43 1097,
    .and32 128 124 127,
    .bit .le 131 43 1099,
    .and32 132 128 131,
    .bit .ge 135 44 1097,
    .and32 136 132 135,
    .bit .le 139 44 1099,
    .and32 140 136 139,
    .bit .ge 143 45 1097,
    .and32 144 140 143,
    .bit .le 147 45 1099,
    .and32 148 144 147,
    .bit .ge 151 46 1097,
    .and32 152 148 151,
    .bit .le 155 46 1099,
    .and32 156 152 155,
    .bit .ge 159 47 1097,
    .and32 160 156 159,
    .bit .le 163 47 1099,
    .and32 164 160 163,
    .bit .ge 167 48 1097,
    .and32 168 164 167,
    .bit .le 171 48 1099,
    .and32 172 168 171,
    .bit .ge 175 49 1097,
    .and32 176 172 175,
    .bit .le 179 49 1099,
    .and32 180 176 179,
    .bit .ge 183 50 1097,
    .and32 184 180 183,
    .bit .le 187 50 1099,
    .and32 188 184 187,
    .bit .ge 191 51 1097,
    .and32 192 188 191,
    .bit .le 195 51 1099,
    .and32 196 192 195,
    .bit .ge 199 52 1097,
    .and32 200 196 199,
    .bit .le 203 52 1099,
    .and32 204 200 203,
    .bit .ge 207 53 1097,
    .and32 208 204 207,
    .bit .le 211 53 1099,
    .and32 212 208 211,
    .bit .ge 215 54 1097,
    .and32 216 212 215,
    .bit .le 219 54 1099,
    .and32 220 216 219,
    .bit .ge 223 55 1097,
    .and32 224 220 223,
    .bit .le 227 55 1099,
    .and32 228 224 227,
    .bit .ge 231 56 1097,
    .and32 232 228 231,
    .bit .le 235 56 1099,
    .and32 236 232 235,
    .bit .ge 239 57 1097,
    .and32 240 236 239,
    .bit .le 243 57 1099,
    .and32 244 240 243,
    .bit .ge 247 58 1097,
    .and32 248 244 247,
    .bit .le 251 58 1099,
    .and32 252 248 251,
    .bit .ge 255 59 1097,
    .and32 256 252 255,
    .bit .le 259 59 1099,
    .and32 260 256 259,
    .bit .ge 263 60 1097,
    .and32 264 260 263,
    .bit .le 267 60 1099,
    .and32 268 264 267,
    .bit .ge 271 61 1097,
    .and32 272 268 271,
    .bit .le 275 61 1099,
    .and32 276 272 275,
    .bit .ge 279 62 1097,
    .and32 280 276 279,
    .bit .le 283 62 1099,
    .and32 284 280 283,
    .bit .ge 287 63 1097,
    .and32 288 284 287,
    .bit .le 291 63 1099,
    .and32 292 288 291,
    .bit .ge 295 64 1097,
    .and32 296 292 295,
    .bit .le 299 64 1099,
    .and32 300 296 299,
    .bit .ge 303 65 1097,
    .and32 304 300 303,
    .bit .le 307 65 1099,
    .and32 308 304 307,
    .bit .ge 311 66 1097,
    .and32 312 308 311,
    .bit .le 315 66 1099,
    .and32 316 312 315,
    .bit .ge 319 67 1097,
    .and32 320 316 319,
    .bit .le 323 67 1099,
    .and32 324 320 323,
    .bit .ge 327 68 1097,
    .and32 328 324 327,
    .bit .le 331 68 1099,
    .and32 332 328 331,
    .bit .ge 335 69 1097,
    .and32 336 332 335,
    .bit .le 339 69 1099,
    .and32 340 336 339,
    .bit .ge 343 70 1097,
    .and32 344 340 343,
    .bit .le 347 70 1099,
    .and32 348 344 347,
    .bit .ge 351 71 1097,
    .and32 352 348 351,
    .bit .le 355 71 1099,
    .and32 356 352 355,
    .bit .ge 359 72 1097,
    .and32 360 356 359,
    .bit .le 363 72 1099,
    .and32 364 360 363,
    .bit .ge 367 73 1097,
    .and32 368 364 367,
    .bit .le 371 73 1099,
    .and32 372 368 371,
    .bit .ge 375 74 1097,
    .and32 376 372 375,
    .bit .le 379 74 1099,
    .and32 380 376 379,
    .bit .ge 383 75 1097,
    .and32 384 380 383,
    .bit .le 387 75 1099,
    .and32 388 384 387,
    .bit .ge 391 76 1097,
    .and32 392 388 391,
    .bit .le 395 76 1099,
    .and32 396 392 395,
    .bit .ge 399 77 1097,
    .and32 400 396 399,
    .bit .le 403 77 1099,
    .and32 404 400 403,
    .bit .ge 407 78 1097,
    .and32 408 404 407,
    .bit .le 411 78 1099,
    .and32 412 408 411,
    .bit .ge 415 79 1097,
    .and32 416 412 415,
    .bit .le 419 79 1099,
    .and32 420 416 419,
    .bit .ge 423 80 1097,
    .and32 424 420 423,
    .bit .le 427 80 1099,
    .and32 428 424 427,
    .bit .ge 431 81 1097,
    .and32 432 428 431,
    .bit .le 435 81 1099,
    .and32 436 432 435,
    .bit .ge 439 82 1097,
    .and32 440 436 439,
    .bit .le 443 82 1099,
    .and32 444 440 443,
    .bit .ge 447 83 1097,
    .and32 448 444 447,
    .bit .le 451 83 1099,
    .and32 452 448 451,
    .bit .ge 455 84 1097,
    .and32 456 452 455,
    .bit .le 459 84 1099,
    .and32 460 456 459,
    .bit .ge 463 85 1097,
    .and32 464 460 463,
    .bit .le 467 85 1099,
    .and32 468 464 467,
    .bit .ge 471 86 1097,
    .and32 472 468 471,
    .bit .le 475 86 1099,
    .and32 476 472 475,
    .bit .ge 479 87 1097,
    .and32 480 476 479,
    .bit .le 483 87 1099,
    .and32 484 480 483,
    .bit .ge 487 88 1097,
    .and32 488 484 487,
    .bit .le 491 88 1099,
    .and32 492 488 491,
    .bit .ge 495 89 1097,
    .and32 496 492 495,
    .bit .le 499 89 1099,
    .and32 500 496 499,
    .bit .ge 503 90 1097,
    .and32 504 500 503,
    .bit .le 507 90 1099,
    .and32 508 504 507,
    .bit .ge 511 91 1097,
    .and32 512 508 511,
    .bit .le 515 91 1099,
    .and32 516 512 515,
    .bit .ge 519 92 1097,
    .and32 520 516 519,
    .bit .le 523 92 1099,
    .and32 524 520 523,
    .bit .ge 527 93 1097,
    .and32 528 524 527,
    .bit .le 531 93 1099,
    .and32 532 528 531,
    .bit .ge 535 94 1097,
    .and32 536 532 535,
    .bit .le 539 94 1099,
    .and32 540 536 539,
    .bit .ge 543 95 1097,
    .and32 544 540 543,
    .bit .le 547 95 1099,
    .and32 548 544 547,
    .bit .ge 551 96 1097,
    .and32 552 548 551,
    .bit .le 555 96 1099,
    .and32 556 552 555,
    .bit .ge 559 97 1097,
    .and32 560 556 559,
    .bit .le 563 97 1099,
    .and32 564 560 563,
    .bit .ge 567 98 1097,
    .and32 568 564 567,
    .bit .le 571 98 1099,
    .and32 572 568 571,
    .bit .ge 575 99 1097,
    .and32 576 572 575,
    .bit .le 579 99 1099,
    .and32 580 576 579,
    .bit .ge 583 100 1097,
    .and32 584 580 583,
    .bit .le 587 100 1099,
    .and32 588 584 587,
    .bit .ge 591 101 1097,
    .and32 592 588 591,
    .bit .le 595 101 1099,
    .and32 596 592 595,
    .bit .ge 599 102 1097,
    .and32 600 596 599,
    .bit .le 603 102 1099,
    .and32 604 600 603,
    .bit .ge 607 103 1097,
    .and32 608 604 607,
    .bit .le 611 103 1099,
    .and32 612 608 611,
    .bit .ge 615 104 1097,
    .and32 616 612 615,
    .bit .le 619 104 1099,
    .and32 620 616 619,
    .bit .ge 623 105 1097,
    .and32 624 620 623,
    .bit .le 627 105 1099,
    .and32 628 624 627,
    .bit .ge 631 106 1097,
    .and32 632 628 631,
    .bit .le 635 106 1099,
    .and32 636 632 635,
    .bit .ge 639 107 1097,
    .and32 640 636 639,
    .bit .le 643 107 1099,
    .and32 644 640 643,
    .bit .ge 647 108 1097,
    .and32 648 644 647,
    .bit .le 651 108 1099,
    .and32 652 648 651,
    .bit .ge 655 109 1097,
    .and32 656 652 655,
    .bit .le 659 109 1099,
    .and32 660 656 659,
    .bit .ge 663 110 1097,
    .and32 664 660 663,
    .bit .le 667 110 1099,
    .and32 668 664 667,
    .bit .ge 671 111 1097,
    .and32 672 668 671,
    .bit .le 675 111 1099,
    .and32 676 672 675,
    .bit .ge 679 112 1097,
    .and32 680 676 679,
    .bit .le 683 112 1099,
    .and32 684 680 683,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 701 1,
    .imm32 699 0], .next⟩,
  ⟨some 3, true, [
    .and32 701 701 684,
    .add32 699 699 1,
    .setpR .lt 3 699 8,
    .movF 1107 203,
    .movF 1108 296,
    .movF 1109 389,
    .movF 1110 482,
    .movF 1111 575,
    .movF 1112 668,
    .movF 1113 761], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 104 3,
    .madw 106 1 56 104,
    .cvta 108 4,
    .madw 110 1 4 108,
    .stF 106 0 1107,
    .stF 106 8 1108,
    .stF 106 16 1109,
    .stF 106 24 1110,
    .stF 106 32 1111,
    .stF 106 40 1112,
    .stF 106 48 1113,
    .st32 110 0 701], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 0, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 50, 0, 51, 0, 52, 0, 53, 0, 54, 0, 55, 0, 56, 0, 57, 0, 58, 0, 59, 0, 60, 0, 61, 0, 62, 0, 63, 0, 64, 0, 65, 0, 66, 0, 67, 0, 68, 0, 69, 0, 70, 0, 71, 0, 72, 0, 73, 0, 74, 0, 75, 0, 76, 0, 77, 0, 78, 0, 79, 0, 80, 0, 81, 0, 82, 0, 83, 0, 84, 0, 85, 0, 86, 0, 87, 0, 88, 0, 89, 0, 90, 0, 91, 0, 92, 0, 93, 0, 94, 0, 95, 0, 96, 0, 97, 0, 98, 0, 99, 0, 100, 0, 101, 0, 102, 0, 103, 0, 104, 0, 105, 0, 106, 0, 107, 0, 108, 0, 109, 0, 110, 0, 111, 0, 112, 0, 113, 0, 114, 0, 115, 0, 116, 0, 117, 0, 118, 0, 119, 0, 120, 0, 121, 0, 122, 0, 123, 0, 124, 0, 125, 0, 126, 0, 127, 0, 128, 0, 129, 0, 130, 0, 131, 0, 132, 0, 133, 0, 134, 0, 135, 0, 136, 0, 137, 0, 138, 0, 139, 0, 140, 0, 141, 0, 142, 0, 143, 0, 144, 0, 145, 0, 146, 0, 147, 0, 148, 0, 149, 0, 150, 0, 151, 0, 152, 0, 153, 0, 154, 0, 155, 0, 156, 0, 157, 0, 158, 0, 159, 0, 160, 0, 161, 0, 162, 0, 163, 0, 164, 0, 165, 0, 166, 0, 167, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(203, (.val 122)), (296, (.val 153)), (389, (.val 184)), (482, (.val 215)), (575, (.val 246)), (668, (.val 277)), (761, (.val 308))], [(701, (.flg true 0)), (684, (.flg false 374144419156711147060143317175368453031918731001855)), (699, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(1107, (.val 0)), (1108, (.val 1)), (1109, (.val 2)), (1110, (.val 3)), (1111, (.val 4)), (1112, (.val 5)), (1113, (.val 6))], [(1, .env), (701, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u36 u37 u38 u39 u40 u41 u42 u43 u44 u45 u46 u47 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex92 : x92 = (u0 * u36))
    (ex93 : x93 = (u6 * u42))
    (ex94 : x94 = (x92 + x93))
    (ex95 : x95 = (x91 + x94))
    (ex96 : x96 = (u1 * u37))
    (ex97 : x97 = (u7 * u43))
    (ex98 : x98 = (x96 + x97))
    (ex99 : x99 = (x91 + x98))
    (ex100 : x100 = (u2 * u38))
    (ex101 : x101 = (u8 * u44))
    (ex102 : x102 = (x100 + x101))
    (ex103 : x103 = (x91 + x102))
    (ex104 : x104 = (u3 * u39))
    (ex105 : x105 = (u9 * u45))
    (ex106 : x106 = (x104 + x105))
    (ex107 : x107 = (x91 + x106))
    (ex108 : x108 = (u4 * u40))
    (ex109 : x109 = (u10 * u46))
    (ex110 : x110 = (x108 + x109))
    (ex111 : x111 = (x91 + x110))
    (ex112 : x112 = (u5 * u41))
    (ex113 : x113 = (u11 * u47))
    (ex114 : x114 = (x112 + x113))
    (ex115 : x115 = (x91 + x114))
    (ex116 : x116 = (x95 + x111))
    (ex117 : x117 = (x91 + x103))
    (ex118 : x118 = (x116 + x117))
    (ex119 : x119 = (x99 + x115))
    (ex120 : x120 = (x91 + x107))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (x118 + x121))
    (ey0 : y0 = (u0 * u36))
    (ey1 : y1 = (u1 * u37))
    (ey2 : y2 = (u2 * u38))
    (ey3 : y3 = (u3 * u39))
    (ey4 : y4 = (u4 * u40))
    (ey5 : y5 = (u5 * u41))
    (ey6 : y6 = (y0 + y1))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (x122 - y10))
    (ey12 : y12 = (u6 * u42))
    (ey13 : y13 = (u7 * u43))
    (ey14 : y14 = (u8 * u44))
    (ey15 : y15 = (u9 * u45))
    (ey16 : y16 = (u10 * u46))
    (ey17 : y17 = (u11 * u47))
    (ey18 : y18 = (y12 + y13))
    (ey19 : y19 = (y14 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (y16 + y20))
    (ey22 : y22 = (y17 + y21))
    : y11 = y22 := by
  have h48 : x94 = u0*u36 + u42*u6 := by linear_combination ex94 + ex92 + ex93
  have h49 : x98 = u1*u37 + u43*u7 := by linear_combination ex98 + ex96 + ex97
  have h50 : x102 = u2*u38 + u44*u8 := by linear_combination ex102 + ex100 + ex101
  have h51 : x106 = u3*u39 + u45*u9 := by linear_combination ex106 + ex104 + ex105
  have h52 : x110 = u10*u46 + u4*u40 := by linear_combination ex110 + ex108 + ex109
  have h53 : x114 = u11*u47 + u41*u5 := by linear_combination ex114 + ex112 + ex113
  have h54 : x95 = u0*u36 + u42*u6 := by linear_combination ex95 + ex91 + h48
  have h55 : x111 = u10*u46 + u4*u40 := by linear_combination ex111 + ex91 + h52
  have h56 : x116 = u0*u36 + u10*u46 + u4*u40 + u42*u6 := by linear_combination ex116 + h54 + h55
  have h57 : x103 = u2*u38 + u44*u8 := by linear_combination ex103 + ex91 + h50
  have h58 : x117 = u2*u38 + u44*u8 := by linear_combination ex117 + ex91 + h57
  have h59 : x118 = u0*u36 + u10*u46 + u2*u38 + u4*u40 + u42*u6 + u44*u8 := by linear_combination ex118 + h56 + h58
  have h60 : x99 = u1*u37 + u43*u7 := by linear_combination ex99 + ex91 + h49
  have h61 : x115 = u11*u47 + u41*u5 := by linear_combination ex115 + ex91 + h53
  have h62 : x119 = u1*u37 + u11*u47 + u41*u5 + u43*u7 := by linear_combination ex119 + h60 + h61
  have h63 : x107 = u3*u39 + u45*u9 := by linear_combination ex107 + ex91 + h51
  have h64 : x120 = u3*u39 + u45*u9 := by linear_combination ex120 + ex91 + h63
  have h65 : x121 = u1*u37 + u11*u47 + u3*u39 + u41*u5 + u43*u7 + u45*u9 := by linear_combination ex121 + h62 + h64
  have h66 : x122 = u0*u36 + u1*u37 + u10*u46 + u11*u47 + u2*u38 + u3*u39 + u4*u40 + u41*u5 + u42*u6 + u43*u7 + u44*u8 + u45*u9 := by linear_combination ex122 + h59 + h65
  have h67 : y6 = u0*u36 + u1*u37 := by linear_combination ey6 + ey0 + ey1
  have h68 : y7 = u0*u36 + u1*u37 + u2*u38 := by linear_combination ey7 + ey2 + h67
  have h69 : y8 = u0*u36 + u1*u37 + u2*u38 + u3*u39 := by linear_combination ey8 + ey3 + h68
  have h70 : y9 = u0*u36 + u1*u37 + u2*u38 + u3*u39 + u4*u40 := by linear_combination ey9 + ey4 + h69
  have h71 : y10 = u0*u36 + u1*u37 + u2*u38 + u3*u39 + u4*u40 + u41*u5 := by linear_combination ey10 + ey5 + h70
  have h72 : y18 = u42*u6 + u43*u7 := by linear_combination ey18 + ey12 + ey13
  have h73 : y19 = u42*u6 + u43*u7 + u44*u8 := by linear_combination ey19 + ey14 + h72
  have h74 : y20 = u42*u6 + u43*u7 + u44*u8 + u45*u9 := by linear_combination ey20 + ey15 + h73
  have h75 : y21 = u10*u46 + u42*u6 + u43*u7 + u44*u8 + u45*u9 := by linear_combination ey21 + ey16 + h74
  have h76 : y11 = u10*u46 + u11*u47 + u42*u6 + u43*u7 + u44*u8 + u45*u9 := by linear_combination ey11 + h66 - h71
  have h77 : y22 = u10*u46 + u11*u47 + u42*u6 + u43*u7 + u44*u8 + u45*u9 := by linear_combination ey22 + ey17 + h75
  have h78 : y11 = y22 := by linear_combination h76 - h77
  exact h78

/-- wnn side balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (((u 5) * (u 41)) + (((u 4) * (u 40)) + (((u 3) * (u 39)) + (((u 2) * (u 38)) + (((u 0) * (u 36)) + ((u 1) * (u 37)))))))) = (((u 11) * (u 47)) + (((u 10) * (u 46)) + (((u 9) * (u 45)) + (((u 8) * (u 44)) + (((u 6) * (u 42)) + ((u 7) * (u 43)))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 5 12 rfl rfl), ← (Graph.input wf s u 41 48 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 40 47 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 39 46 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 38 45 rfl rfl), ← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 36 43 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 37 44 rfl rfl), ← (Graph.input wf s u 11 18 rfl rfl), ← (Graph.input wf s u 47 54 rfl rfl), ← (Graph.input wf s u 10 17 rfl rfl), ← (Graph.input wf s u 46 53 rfl rfl), ← (Graph.input wf s u 9 16 rfl rfl), ← (Graph.input wf s u 45 52 rfl rfl), ← (Graph.input wf s u 8 15 rfl rfl), ← (Graph.input wf s u 44 51 rfl rfl), ← (Graph.input wf s u 6 13 rfl rfl), ← (Graph.input wf s u 42 49 rfl rfl), ← (Graph.input wf s u 7 14 rfl rfl), ← (Graph.input wf s u 43 50 rfl rfl)]
  exact core0 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 92 (.bin .mul 7 43) rfl rfl) (Graph.row wf s u 2 93 (.bin .mul 13 49) rfl rfl) (Graph.row wf s u 3 94 (.bin .add 92 93) rfl rfl) (Graph.row wf s u 4 95 (.bin .add 91 94) rfl rfl) (Graph.row wf s u 5 96 (.bin .mul 8 44) rfl rfl) (Graph.row wf s u 6 97 (.bin .mul 14 50) rfl rfl) (Graph.row wf s u 7 98 (.bin .add 96 97) rfl rfl) (Graph.row wf s u 8 99 (.bin .add 91 98) rfl rfl) (Graph.row wf s u 9 100 (.bin .mul 9 45) rfl rfl) (Graph.row wf s u 10 101 (.bin .mul 15 51) rfl rfl) (Graph.row wf s u 11 102 (.bin .add 100 101) rfl rfl) (Graph.row wf s u 12 103 (.bin .add 91 102) rfl rfl) (Graph.row wf s u 13 104 (.bin .mul 10 46) rfl rfl) (Graph.row wf s u 14 105 (.bin .mul 16 52) rfl rfl) (Graph.row wf s u 15 106 (.bin .add 104 105) rfl rfl) (Graph.row wf s u 16 107 (.bin .add 91 106) rfl rfl) (Graph.row wf s u 17 108 (.bin .mul 11 47) rfl rfl) (Graph.row wf s u 18 109 (.bin .mul 17 53) rfl rfl) (Graph.row wf s u 19 110 (.bin .add 108 109) rfl rfl) (Graph.row wf s u 20 111 (.bin .add 91 110) rfl rfl) (Graph.row wf s u 21 112 (.bin .mul 12 48) rfl rfl) (Graph.row wf s u 22 113 (.bin .mul 18 54) rfl rfl) (Graph.row wf s u 23 114 (.bin .add 112 113) rfl rfl) (Graph.row wf s u 24 115 (.bin .add 91 114) rfl rfl) (Graph.row wf s u 25 116 (.bin .add 95 111) rfl rfl) (Graph.row wf s u 26 117 (.bin .add 91 103) rfl rfl) (Graph.row wf s u 27 118 (.bin .add 116 117) rfl rfl) (Graph.row wf s u 28 119 (.bin .add 99 115) rfl rfl) (Graph.row wf s u 29 120 (.bin .add 91 107) rfl rfl) (Graph.row wf s u 30 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 31 122 (.bin .add 118 121) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u36 u37 u38 u39 u40 u41 u42 u43 u44 u45 u46 u47 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex92 : x92 = (u0 * u36))
    (ex93 : x93 = (u6 * u42))
    (ex94 : x94 = (x92 + x93))
    (ex95 : x95 = (x91 + x94))
    (ex96 : x96 = (u1 * u37))
    (ex97 : x97 = (u7 * u43))
    (ex98 : x98 = (x96 + x97))
    (ex99 : x99 = (x91 + x98))
    (ex100 : x100 = (u2 * u38))
    (ex101 : x101 = (u8 * u44))
    (ex102 : x102 = (x100 + x101))
    (ex103 : x103 = (x91 + x102))
    (ex104 : x104 = (u3 * u39))
    (ex105 : x105 = (u9 * u45))
    (ex106 : x106 = (x104 + x105))
    (ex107 : x107 = (x91 + x106))
    (ex108 : x108 = (u4 * u40))
    (ex109 : x109 = (u10 * u46))
    (ex110 : x110 = (x108 + x109))
    (ex111 : x111 = (x91 + x110))
    (ex112 : x112 = (u5 * u41))
    (ex113 : x113 = (u11 * u47))
    (ex114 : x114 = (x112 + x113))
    (ex115 : x115 = (x91 + x114))
    (ex116 : x116 = (x95 + x111))
    (ex117 : x117 = (x91 + x103))
    (ex118 : x118 = (x116 + x117))
    (ex119 : x119 = (x99 + x115))
    (ex120 : x120 = (x91 + x107))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (x118 + x121))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g72 : x309 ≤ u36 + ((0:ℕ):ℝ)/2^0)
    (g73 : u36 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g74 : x309 ≤ u37 + ((0:ℕ):ℝ)/2^0)
    (g75 : u37 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g76 : x309 ≤ u38 + ((0:ℕ):ℝ)/2^0)
    (g77 : u38 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g78 : x309 ≤ u39 + ((0:ℕ):ℝ)/2^0)
    (g79 : u39 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g80 : x309 ≤ u40 + ((0:ℕ):ℝ)/2^0)
    (g81 : u40 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g82 : x309 ≤ u41 + ((0:ℕ):ℝ)/2^0)
    (g83 : u41 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g84 : x309 ≤ u42 + ((0:ℕ):ℝ)/2^0)
    (g85 : u42 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g86 : x309 ≤ u43 + ((0:ℕ):ℝ)/2^0)
    (g87 : u43 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g88 : x309 ≤ u44 + ((0:ℕ):ℝ)/2^0)
    (g89 : u44 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g90 : x309 ≤ u45 + ((0:ℕ):ℝ)/2^0)
    (g91 : u45 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g92 : x309 ≤ u46 + ((0:ℕ):ℝ)/2^0)
    (g93 : u46 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g94 : x309 ≤ u47 + ((0:ℕ):ℝ)/2^0)
    (g95 : u47 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-192:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x122 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u36 := by linear_combination g72 - ex309
  have bd7 : u36 ≤ (4:ℝ) := by linear_combination g73 + ex310
  have bd8 : |u36| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x92| ≤ (16:ℝ) := by rw [ex92, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u42 := by linear_combination g84 - ex309
  have bd15 : u42 ≤ (4:ℝ) := by linear_combination g85 + ex310
  have bd16 : |u42| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x93| ≤ (16:ℝ) := by rw [ex93, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x94| ≤ (32:ℝ) := by rw [ex94]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x95| ≤ (32:ℝ) := by rw [ex95]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u40 := by linear_combination g80 - ex309
  have bd26 : u40 ≤ (4:ℝ) := by linear_combination g81 + ex310
  have bd27 : |u40| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x108| ≤ (16:ℝ) := by rw [ex108, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u46 := by linear_combination g92 - ex309
  have bd33 : u46 ≤ (4:ℝ) := by linear_combination g93 + ex310
  have bd34 : |u46| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x109| ≤ (16:ℝ) := by rw [ex109, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x110| ≤ (32:ℝ) := by rw [ex110]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x111| ≤ (32:ℝ) := by rw [ex111]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x116| ≤ (64:ℝ) := by rw [ex116]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u38 := by linear_combination g76 - ex309
  have bd44 : u38 ≤ (4:ℝ) := by linear_combination g77 + ex310
  have bd45 : |u38| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x100| ≤ (16:ℝ) := by rw [ex100, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u44 := by linear_combination g88 - ex309
  have bd51 : u44 ≤ (4:ℝ) := by linear_combination g89 + ex310
  have bd52 : |u44| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x101| ≤ (16:ℝ) := by rw [ex101, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x102| ≤ (32:ℝ) := by rw [ex102]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x103| ≤ (32:ℝ) := by rw [ex103]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x117| ≤ (32:ℝ) := by rw [ex117]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x118| ≤ (96:ℝ) := by rw [ex118]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u37 := by linear_combination g74 - ex309
  have bd63 : u37 ≤ (4:ℝ) := by linear_combination g75 + ex310
  have bd64 : |u37| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x96| ≤ (16:ℝ) := by rw [ex96, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u43 := by linear_combination g86 - ex309
  have bd70 : u43 ≤ (4:ℝ) := by linear_combination g87 + ex310
  have bd71 : |u43| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x97| ≤ (16:ℝ) := by rw [ex97, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x98| ≤ (32:ℝ) := by rw [ex98]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x99| ≤ (32:ℝ) := by rw [ex99]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u41 := by linear_combination g82 - ex309
  have bd79 : u41 ≤ (4:ℝ) := by linear_combination g83 + ex310
  have bd80 : |u41| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x112| ≤ (16:ℝ) := by rw [ex112, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u47 := by linear_combination g94 - ex309
  have bd86 : u47 ≤ (4:ℝ) := by linear_combination g95 + ex310
  have bd87 : |u47| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x113| ≤ (16:ℝ) := by rw [ex113, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x114| ≤ (32:ℝ) := by rw [ex114]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x115| ≤ (32:ℝ) := by rw [ex115]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x119| ≤ (64:ℝ) := by rw [ex119]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u39 := by linear_combination g78 - ex309
  have bd96 : u39 ≤ (4:ℝ) := by linear_combination g79 + ex310
  have bd97 : |u39| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x104| ≤ (16:ℝ) := by rw [ex104, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u45 := by linear_combination g90 - ex309
  have bd103 : u45 ≤ (4:ℝ) := by linear_combination g91 + ex310
  have bd104 : |u45| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x105| ≤ (16:ℝ) := by rw [ex105, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x106| ≤ (32:ℝ) := by rw [ex106]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x107| ≤ (32:ℝ) := by rw [ex107]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x120| ≤ (32:ℝ) := by rw [ex120]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x121| ≤ (96:ℝ) := by rw [ex121]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x122| ≤ (192:ℝ) := by rw [ex122]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans (by rw [ey0]; norm_num) (abs_le.mp bd111).1

/-- wnn lower bound -/
def Fact1 (s u n : Nat → ℝ) : Prop := (-192:ℝ) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 309) (g.valR s u 310) (-192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 92 (.bin .mul 7 43) rfl rfl) (Graph.row wf s u 2 93 (.bin .mul 13 49) rfl rfl) (Graph.row wf s u 3 94 (.bin .add 92 93) rfl rfl) (Graph.row wf s u 4 95 (.bin .add 91 94) rfl rfl) (Graph.row wf s u 5 96 (.bin .mul 8 44) rfl rfl) (Graph.row wf s u 6 97 (.bin .mul 14 50) rfl rfl) (Graph.row wf s u 7 98 (.bin .add 96 97) rfl rfl) (Graph.row wf s u 8 99 (.bin .add 91 98) rfl rfl) (Graph.row wf s u 9 100 (.bin .mul 9 45) rfl rfl) (Graph.row wf s u 10 101 (.bin .mul 15 51) rfl rfl) (Graph.row wf s u 11 102 (.bin .add 100 101) rfl rfl) (Graph.row wf s u 12 103 (.bin .add 91 102) rfl rfl) (Graph.row wf s u 13 104 (.bin .mul 10 46) rfl rfl) (Graph.row wf s u 14 105 (.bin .mul 16 52) rfl rfl) (Graph.row wf s u 15 106 (.bin .add 104 105) rfl rfl) (Graph.row wf s u 16 107 (.bin .add 91 106) rfl rfl) (Graph.row wf s u 17 108 (.bin .mul 11 47) rfl rfl) (Graph.row wf s u 18 109 (.bin .mul 17 53) rfl rfl) (Graph.row wf s u 19 110 (.bin .add 108 109) rfl rfl) (Graph.row wf s u 20 111 (.bin .add 91 110) rfl rfl) (Graph.row wf s u 21 112 (.bin .mul 12 48) rfl rfl) (Graph.row wf s u 22 113 (.bin .mul 18 54) rfl rfl) (Graph.row wf s u 23 114 (.bin .add 112 113) rfl rfl) (Graph.row wf s u 24 115 (.bin .add 91 114) rfl rfl) (Graph.row wf s u 25 116 (.bin .add 95 111) rfl rfl) (Graph.row wf s u 26 117 (.bin .add 91 103) rfl rfl) (Graph.row wf s u 27 118 (.bin .add 116 117) rfl rfl) (Graph.row wf s u 28 119 (.bin .add 99 115) rfl rfl) (Graph.row wf s u 29 120 (.bin .add 91 107) rfl rfl) (Graph.row wf s u 30 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 31 122 (.bin .add 118 121) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 72 ⟨.ge, 43, 309⟩ rfl) (h.get 73 ⟨.le, 43, 310⟩ rfl) (h.get 74 ⟨.ge, 44, 309⟩ rfl) (h.get 75 ⟨.le, 44, 310⟩ rfl) (h.get 76 ⟨.ge, 45, 309⟩ rfl) (h.get 77 ⟨.le, 45, 310⟩ rfl) (h.get 78 ⟨.ge, 46, 309⟩ rfl) (h.get 79 ⟨.le, 46, 310⟩ rfl) (h.get 80 ⟨.ge, 47, 309⟩ rfl) (h.get 81 ⟨.le, 47, 310⟩ rfl) (h.get 82 ⟨.ge, 48, 309⟩ rfl) (h.get 83 ⟨.le, 48, 310⟩ rfl) (h.get 84 ⟨.ge, 49, 309⟩ rfl) (h.get 85 ⟨.le, 49, 310⟩ rfl) (h.get 86 ⟨.ge, 50, 309⟩ rfl) (h.get 87 ⟨.le, 50, 310⟩ rfl) (h.get 88 ⟨.ge, 51, 309⟩ rfl) (h.get 89 ⟨.le, 51, 310⟩ rfl) (h.get 90 ⟨.ge, 52, 309⟩ rfl) (h.get 91 ⟨.le, 52, 310⟩ rfl) (h.get 92 ⟨.ge, 53, 309⟩ rfl) (h.get 93 ⟨.le, 53, 310⟩ rfl) (h.get 94 ⟨.ge, 54, 309⟩ rfl) (h.get 95 ⟨.le, 54, 310⟩ rfl) (by norm_num)

theorem core2 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u36 u37 u38 u39 u40 u41 u42 u43 u44 u45 u46 u47 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex92 : x92 = (u0 * u36))
    (ex93 : x93 = (u6 * u42))
    (ex94 : x94 = (x92 + x93))
    (ex95 : x95 = (x91 + x94))
    (ex96 : x96 = (u1 * u37))
    (ex97 : x97 = (u7 * u43))
    (ex98 : x98 = (x96 + x97))
    (ex99 : x99 = (x91 + x98))
    (ex100 : x100 = (u2 * u38))
    (ex101 : x101 = (u8 * u44))
    (ex102 : x102 = (x100 + x101))
    (ex103 : x103 = (x91 + x102))
    (ex104 : x104 = (u3 * u39))
    (ex105 : x105 = (u9 * u45))
    (ex106 : x106 = (x104 + x105))
    (ex107 : x107 = (x91 + x106))
    (ex108 : x108 = (u4 * u40))
    (ex109 : x109 = (u10 * u46))
    (ex110 : x110 = (x108 + x109))
    (ex111 : x111 = (x91 + x110))
    (ex112 : x112 = (u5 * u41))
    (ex113 : x113 = (u11 * u47))
    (ex114 : x114 = (x112 + x113))
    (ex115 : x115 = (x91 + x114))
    (ex116 : x116 = (x95 + x111))
    (ex117 : x117 = (x91 + x103))
    (ex118 : x118 = (x116 + x117))
    (ex119 : x119 = (x99 + x115))
    (ex120 : x120 = (x91 + x107))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (x118 + x121))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g72 : x309 ≤ u36 + ((0:ℕ):ℝ)/2^0)
    (g73 : u36 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g74 : x309 ≤ u37 + ((0:ℕ):ℝ)/2^0)
    (g75 : u37 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g76 : x309 ≤ u38 + ((0:ℕ):ℝ)/2^0)
    (g77 : u38 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g78 : x309 ≤ u39 + ((0:ℕ):ℝ)/2^0)
    (g79 : u39 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g80 : x309 ≤ u40 + ((0:ℕ):ℝ)/2^0)
    (g81 : u40 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g82 : x309 ≤ u41 + ((0:ℕ):ℝ)/2^0)
    (g83 : u41 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g84 : x309 ≤ u42 + ((0:ℕ):ℝ)/2^0)
    (g85 : u42 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g86 : x309 ≤ u43 + ((0:ℕ):ℝ)/2^0)
    (g87 : u43 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g88 : x309 ≤ u44 + ((0:ℕ):ℝ)/2^0)
    (g89 : u44 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g90 : x309 ≤ u45 + ((0:ℕ):ℝ)/2^0)
    (g91 : u45 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g92 : x309 ≤ u46 + ((0:ℕ):ℝ)/2^0)
    (g93 : u46 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g94 : x309 ≤ u47 + ((0:ℕ):ℝ)/2^0)
    (g95 : u47 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((192:ℤ):ℝ)/((1:ℕ):ℝ))
    : x122 ≤ y0 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u36 := by linear_combination g72 - ex309
  have bd7 : u36 ≤ (4:ℝ) := by linear_combination g73 + ex310
  have bd8 : |u36| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x92| ≤ (16:ℝ) := by rw [ex92, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u42 := by linear_combination g84 - ex309
  have bd15 : u42 ≤ (4:ℝ) := by linear_combination g85 + ex310
  have bd16 : |u42| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x93| ≤ (16:ℝ) := by rw [ex93, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x94| ≤ (32:ℝ) := by rw [ex94]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x95| ≤ (32:ℝ) := by rw [ex95]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u40 := by linear_combination g80 - ex309
  have bd26 : u40 ≤ (4:ℝ) := by linear_combination g81 + ex310
  have bd27 : |u40| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x108| ≤ (16:ℝ) := by rw [ex108, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u46 := by linear_combination g92 - ex309
  have bd33 : u46 ≤ (4:ℝ) := by linear_combination g93 + ex310
  have bd34 : |u46| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x109| ≤ (16:ℝ) := by rw [ex109, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x110| ≤ (32:ℝ) := by rw [ex110]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x111| ≤ (32:ℝ) := by rw [ex111]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x116| ≤ (64:ℝ) := by rw [ex116]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u38 := by linear_combination g76 - ex309
  have bd44 : u38 ≤ (4:ℝ) := by linear_combination g77 + ex310
  have bd45 : |u38| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x100| ≤ (16:ℝ) := by rw [ex100, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u44 := by linear_combination g88 - ex309
  have bd51 : u44 ≤ (4:ℝ) := by linear_combination g89 + ex310
  have bd52 : |u44| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x101| ≤ (16:ℝ) := by rw [ex101, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x102| ≤ (32:ℝ) := by rw [ex102]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x103| ≤ (32:ℝ) := by rw [ex103]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x117| ≤ (32:ℝ) := by rw [ex117]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x118| ≤ (96:ℝ) := by rw [ex118]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u37 := by linear_combination g74 - ex309
  have bd63 : u37 ≤ (4:ℝ) := by linear_combination g75 + ex310
  have bd64 : |u37| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x96| ≤ (16:ℝ) := by rw [ex96, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u43 := by linear_combination g86 - ex309
  have bd70 : u43 ≤ (4:ℝ) := by linear_combination g87 + ex310
  have bd71 : |u43| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x97| ≤ (16:ℝ) := by rw [ex97, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x98| ≤ (32:ℝ) := by rw [ex98]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x99| ≤ (32:ℝ) := by rw [ex99]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u41 := by linear_combination g82 - ex309
  have bd79 : u41 ≤ (4:ℝ) := by linear_combination g83 + ex310
  have bd80 : |u41| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x112| ≤ (16:ℝ) := by rw [ex112, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u47 := by linear_combination g94 - ex309
  have bd86 : u47 ≤ (4:ℝ) := by linear_combination g95 + ex310
  have bd87 : |u47| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x113| ≤ (16:ℝ) := by rw [ex113, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x114| ≤ (32:ℝ) := by rw [ex114]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x115| ≤ (32:ℝ) := by rw [ex115]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x119| ≤ (64:ℝ) := by rw [ex119]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u39 := by linear_combination g78 - ex309
  have bd96 : u39 ≤ (4:ℝ) := by linear_combination g79 + ex310
  have bd97 : |u39| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x104| ≤ (16:ℝ) := by rw [ex104, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u45 := by linear_combination g90 - ex309
  have bd103 : u45 ≤ (4:ℝ) := by linear_combination g91 + ex310
  have bd104 : |u45| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x105| ≤ (16:ℝ) := by rw [ex105, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x106| ≤ (32:ℝ) := by rw [ex106]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x107| ≤ (32:ℝ) := by rw [ex107]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x120| ≤ (32:ℝ) := by rw [ex120]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x121| ≤ (96:ℝ) := by rw [ex121]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x122| ≤ (192:ℝ) := by rw [ex122]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans ((le_abs_self _).trans bd111) (by rw [ey0]; norm_num)

/-- wnn upper bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (192:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 309) (g.valR s u 310) (192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 92 (.bin .mul 7 43) rfl rfl) (Graph.row wf s u 2 93 (.bin .mul 13 49) rfl rfl) (Graph.row wf s u 3 94 (.bin .add 92 93) rfl rfl) (Graph.row wf s u 4 95 (.bin .add 91 94) rfl rfl) (Graph.row wf s u 5 96 (.bin .mul 8 44) rfl rfl) (Graph.row wf s u 6 97 (.bin .mul 14 50) rfl rfl) (Graph.row wf s u 7 98 (.bin .add 96 97) rfl rfl) (Graph.row wf s u 8 99 (.bin .add 91 98) rfl rfl) (Graph.row wf s u 9 100 (.bin .mul 9 45) rfl rfl) (Graph.row wf s u 10 101 (.bin .mul 15 51) rfl rfl) (Graph.row wf s u 11 102 (.bin .add 100 101) rfl rfl) (Graph.row wf s u 12 103 (.bin .add 91 102) rfl rfl) (Graph.row wf s u 13 104 (.bin .mul 10 46) rfl rfl) (Graph.row wf s u 14 105 (.bin .mul 16 52) rfl rfl) (Graph.row wf s u 15 106 (.bin .add 104 105) rfl rfl) (Graph.row wf s u 16 107 (.bin .add 91 106) rfl rfl) (Graph.row wf s u 17 108 (.bin .mul 11 47) rfl rfl) (Graph.row wf s u 18 109 (.bin .mul 17 53) rfl rfl) (Graph.row wf s u 19 110 (.bin .add 108 109) rfl rfl) (Graph.row wf s u 20 111 (.bin .add 91 110) rfl rfl) (Graph.row wf s u 21 112 (.bin .mul 12 48) rfl rfl) (Graph.row wf s u 22 113 (.bin .mul 18 54) rfl rfl) (Graph.row wf s u 23 114 (.bin .add 112 113) rfl rfl) (Graph.row wf s u 24 115 (.bin .add 91 114) rfl rfl) (Graph.row wf s u 25 116 (.bin .add 95 111) rfl rfl) (Graph.row wf s u 26 117 (.bin .add 91 103) rfl rfl) (Graph.row wf s u 27 118 (.bin .add 116 117) rfl rfl) (Graph.row wf s u 28 119 (.bin .add 99 115) rfl rfl) (Graph.row wf s u 29 120 (.bin .add 91 107) rfl rfl) (Graph.row wf s u 30 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 31 122 (.bin .add 118 121) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 72 ⟨.ge, 43, 309⟩ rfl) (h.get 73 ⟨.le, 43, 310⟩ rfl) (h.get 74 ⟨.ge, 44, 309⟩ rfl) (h.get 75 ⟨.le, 44, 310⟩ rfl) (h.get 76 ⟨.ge, 45, 309⟩ rfl) (h.get 77 ⟨.le, 45, 310⟩ rfl) (h.get 78 ⟨.ge, 46, 309⟩ rfl) (h.get 79 ⟨.le, 46, 310⟩ rfl) (h.get 80 ⟨.ge, 47, 309⟩ rfl) (h.get 81 ⟨.le, 47, 310⟩ rfl) (h.get 82 ⟨.ge, 48, 309⟩ rfl) (h.get 83 ⟨.le, 48, 310⟩ rfl) (h.get 84 ⟨.ge, 49, 309⟩ rfl) (h.get 85 ⟨.le, 49, 310⟩ rfl) (h.get 86 ⟨.ge, 50, 309⟩ rfl) (h.get 87 ⟨.le, 50, 310⟩ rfl) (h.get 88 ⟨.ge, 51, 309⟩ rfl) (h.get 89 ⟨.le, 51, 310⟩ rfl) (h.get 90 ⟨.ge, 52, 309⟩ rfl) (h.get 91 ⟨.le, 52, 310⟩ rfl) (h.get 92 ⟨.ge, 53, 309⟩ rfl) (h.get 93 ⟨.le, 53, 310⟩ rfl) (h.get 94 ⟨.ge, 54, 309⟩ rfl) (h.get 95 ⟨.le, 54, 310⟩ rfl) (by norm_num)

theorem core3 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u48 u49 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 x91 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 x144 x145 x146 x147 x148 x149 x150 x151 x152 x153 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex123 : x123 = (u0 * u48))
    (ex124 : x124 = (u6 * u54))
    (ex125 : x125 = (x123 + x124))
    (ex126 : x126 = (x91 + x125))
    (ex127 : x127 = (u1 * u49))
    (ex128 : x128 = (u7 * u55))
    (ex129 : x129 = (x127 + x128))
    (ex130 : x130 = (x91 + x129))
    (ex131 : x131 = (u2 * u50))
    (ex132 : x132 = (u8 * u56))
    (ex133 : x133 = (x131 + x132))
    (ex134 : x134 = (x91 + x133))
    (ex135 : x135 = (u3 * u51))
    (ex136 : x136 = (u9 * u57))
    (ex137 : x137 = (x135 + x136))
    (ex138 : x138 = (x91 + x137))
    (ex139 : x139 = (u4 * u52))
    (ex140 : x140 = (u10 * u58))
    (ex141 : x141 = (x139 + x140))
    (ex142 : x142 = (x91 + x141))
    (ex143 : x143 = (u5 * u53))
    (ex144 : x144 = (u11 * u59))
    (ex145 : x145 = (x143 + x144))
    (ex146 : x146 = (x91 + x145))
    (ex147 : x147 = (x126 + x142))
    (ex148 : x148 = (x91 + x134))
    (ex149 : x149 = (x147 + x148))
    (ex150 : x150 = (x130 + x146))
    (ex151 : x151 = (x91 + x138))
    (ex152 : x152 = (x150 + x151))
    (ex153 : x153 = (x149 + x152))
    (ey0 : y0 = (u0 * u48))
    (ey1 : y1 = (u1 * u49))
    (ey2 : y2 = (u2 * u50))
    (ey3 : y3 = (u3 * u51))
    (ey4 : y4 = (u4 * u52))
    (ey5 : y5 = (u5 * u53))
    (ey6 : y6 = (y0 + y1))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (x153 - y10))
    (ey12 : y12 = (u6 * u54))
    (ey13 : y13 = (u7 * u55))
    (ey14 : y14 = (u8 * u56))
    (ey15 : y15 = (u9 * u57))
    (ey16 : y16 = (u10 * u58))
    (ey17 : y17 = (u11 * u59))
    (ey18 : y18 = (y12 + y13))
    (ey19 : y19 = (y14 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (y16 + y20))
    (ey22 : y22 = (y17 + y21))
    : y11 = y22 := by
  have h48 : x125 = u0*u48 + u54*u6 := by linear_combination ex125 + ex123 + ex124
  have h49 : x129 = u1*u49 + u55*u7 := by linear_combination ex129 + ex127 + ex128
  have h50 : x133 = u2*u50 + u56*u8 := by linear_combination ex133 + ex131 + ex132
  have h51 : x137 = u3*u51 + u57*u9 := by linear_combination ex137 + ex135 + ex136
  have h52 : x141 = u10*u58 + u4*u52 := by linear_combination ex141 + ex139 + ex140
  have h53 : x145 = u11*u59 + u5*u53 := by linear_combination ex145 + ex143 + ex144
  have h54 : x126 = u0*u48 + u54*u6 := by linear_combination ex126 + ex91 + h48
  have h55 : x142 = u10*u58 + u4*u52 := by linear_combination ex142 + ex91 + h52
  have h56 : x147 = u0*u48 + u10*u58 + u4*u52 + u54*u6 := by linear_combination ex147 + h54 + h55
  have h57 : x134 = u2*u50 + u56*u8 := by linear_combination ex134 + ex91 + h50
  have h58 : x148 = u2*u50 + u56*u8 := by linear_combination ex148 + ex91 + h57
  have h59 : x149 = u0*u48 + u10*u58 + u2*u50 + u4*u52 + u54*u6 + u56*u8 := by linear_combination ex149 + h56 + h58
  have h60 : x130 = u1*u49 + u55*u7 := by linear_combination ex130 + ex91 + h49
  have h61 : x146 = u11*u59 + u5*u53 := by linear_combination ex146 + ex91 + h53
  have h62 : x150 = u1*u49 + u11*u59 + u5*u53 + u55*u7 := by linear_combination ex150 + h60 + h61
  have h63 : x138 = u3*u51 + u57*u9 := by linear_combination ex138 + ex91 + h51
  have h64 : x151 = u3*u51 + u57*u9 := by linear_combination ex151 + ex91 + h63
  have h65 : x152 = u1*u49 + u11*u59 + u3*u51 + u5*u53 + u55*u7 + u57*u9 := by linear_combination ex152 + h62 + h64
  have h66 : x153 = u0*u48 + u1*u49 + u10*u58 + u11*u59 + u2*u50 + u3*u51 + u4*u52 + u5*u53 + u54*u6 + u55*u7 + u56*u8 + u57*u9 := by linear_combination ex153 + h59 + h65
  have h67 : y6 = u0*u48 + u1*u49 := by linear_combination ey6 + ey0 + ey1
  have h68 : y7 = u0*u48 + u1*u49 + u2*u50 := by linear_combination ey7 + ey2 + h67
  have h69 : y8 = u0*u48 + u1*u49 + u2*u50 + u3*u51 := by linear_combination ey8 + ey3 + h68
  have h70 : y9 = u0*u48 + u1*u49 + u2*u50 + u3*u51 + u4*u52 := by linear_combination ey9 + ey4 + h69
  have h71 : y10 = u0*u48 + u1*u49 + u2*u50 + u3*u51 + u4*u52 + u5*u53 := by linear_combination ey10 + ey5 + h70
  have h72 : y18 = u54*u6 + u55*u7 := by linear_combination ey18 + ey12 + ey13
  have h73 : y19 = u54*u6 + u55*u7 + u56*u8 := by linear_combination ey19 + ey14 + h72
  have h74 : y20 = u54*u6 + u55*u7 + u56*u8 + u57*u9 := by linear_combination ey20 + ey15 + h73
  have h75 : y21 = u10*u58 + u54*u6 + u55*u7 + u56*u8 + u57*u9 := by linear_combination ey21 + ey16 + h74
  have h76 : y11 = u10*u58 + u11*u59 + u54*u6 + u55*u7 + u56*u8 + u57*u9 := by linear_combination ey11 + h66 - h71
  have h77 : y22 = u10*u58 + u11*u59 + u54*u6 + u55*u7 + u56*u8 + u57*u9 := by linear_combination ey22 + ey17 + h75
  have h78 : y11 = y22 := by linear_combination h76 - h77
  exact h78

/-- wn1 side balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 1) - (((u 5) * (u 53)) + (((u 4) * (u 52)) + (((u 3) * (u 51)) + (((u 2) * (u 50)) + (((u 0) * (u 48)) + ((u 1) * (u 49)))))))) = (((u 11) * (u 59)) + (((u 10) * (u 58)) + (((u 9) * (u 57)) + (((u 8) * (u 56)) + (((u 6) * (u 54)) + ((u 7) * (u 55)))))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 5 12 rfl rfl), ← (Graph.input wf s u 53 60 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 52 59 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 51 58 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 50 57 rfl rfl), ← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 48 55 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 49 56 rfl rfl), ← (Graph.input wf s u 11 18 rfl rfl), ← (Graph.input wf s u 59 66 rfl rfl), ← (Graph.input wf s u 10 17 rfl rfl), ← (Graph.input wf s u 58 65 rfl rfl), ← (Graph.input wf s u 9 16 rfl rfl), ← (Graph.input wf s u 57 64 rfl rfl), ← (Graph.input wf s u 8 15 rfl rfl), ← (Graph.input wf s u 56 63 rfl rfl), ← (Graph.input wf s u 6 13 rfl rfl), ← (Graph.input wf s u 54 61 rfl rfl), ← (Graph.input wf s u 7 14 rfl rfl), ← (Graph.input wf s u 55 62 rfl rfl)]
  exact core3 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 91) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 143) (g.valR s u 144) (g.valR s u 145) (g.valR s u 146) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (g.valR s u 153) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 32 123 (.bin .mul 7 55) rfl rfl) (Graph.row wf s u 33 124 (.bin .mul 13 61) rfl rfl) (Graph.row wf s u 34 125 (.bin .add 123 124) rfl rfl) (Graph.row wf s u 35 126 (.bin .add 91 125) rfl rfl) (Graph.row wf s u 36 127 (.bin .mul 8 56) rfl rfl) (Graph.row wf s u 37 128 (.bin .mul 14 62) rfl rfl) (Graph.row wf s u 38 129 (.bin .add 127 128) rfl rfl) (Graph.row wf s u 39 130 (.bin .add 91 129) rfl rfl) (Graph.row wf s u 40 131 (.bin .mul 9 57) rfl rfl) (Graph.row wf s u 41 132 (.bin .mul 15 63) rfl rfl) (Graph.row wf s u 42 133 (.bin .add 131 132) rfl rfl) (Graph.row wf s u 43 134 (.bin .add 91 133) rfl rfl) (Graph.row wf s u 44 135 (.bin .mul 10 58) rfl rfl) (Graph.row wf s u 45 136 (.bin .mul 16 64) rfl rfl) (Graph.row wf s u 46 137 (.bin .add 135 136) rfl rfl) (Graph.row wf s u 47 138 (.bin .add 91 137) rfl rfl) (Graph.row wf s u 48 139 (.bin .mul 11 59) rfl rfl) (Graph.row wf s u 49 140 (.bin .mul 17 65) rfl rfl) (Graph.row wf s u 50 141 (.bin .add 139 140) rfl rfl) (Graph.row wf s u 51 142 (.bin .add 91 141) rfl rfl) (Graph.row wf s u 52 143 (.bin .mul 12 60) rfl rfl) (Graph.row wf s u 53 144 (.bin .mul 18 66) rfl rfl) (Graph.row wf s u 54 145 (.bin .add 143 144) rfl rfl) (Graph.row wf s u 55 146 (.bin .add 91 145) rfl rfl) (Graph.row wf s u 56 147 (.bin .add 126 142) rfl rfl) (Graph.row wf s u 57 148 (.bin .add 91 134) rfl rfl) (Graph.row wf s u 58 149 (.bin .add 147 148) rfl rfl) (Graph.row wf s u 59 150 (.bin .add 130 146) rfl rfl) (Graph.row wf s u 60 151 (.bin .add 91 138) rfl rfl) (Graph.row wf s u 61 152 (.bin .add 150 151) rfl rfl) (Graph.row wf s u 62 153 (.bin .add 149 152) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u48 u49 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 x91 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 x144 x145 x146 x147 x148 x149 x150 x151 x152 x153 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex123 : x123 = (u0 * u48))
    (ex124 : x124 = (u6 * u54))
    (ex125 : x125 = (x123 + x124))
    (ex126 : x126 = (x91 + x125))
    (ex127 : x127 = (u1 * u49))
    (ex128 : x128 = (u7 * u55))
    (ex129 : x129 = (x127 + x128))
    (ex130 : x130 = (x91 + x129))
    (ex131 : x131 = (u2 * u50))
    (ex132 : x132 = (u8 * u56))
    (ex133 : x133 = (x131 + x132))
    (ex134 : x134 = (x91 + x133))
    (ex135 : x135 = (u3 * u51))
    (ex136 : x136 = (u9 * u57))
    (ex137 : x137 = (x135 + x136))
    (ex138 : x138 = (x91 + x137))
    (ex139 : x139 = (u4 * u52))
    (ex140 : x140 = (u10 * u58))
    (ex141 : x141 = (x139 + x140))
    (ex142 : x142 = (x91 + x141))
    (ex143 : x143 = (u5 * u53))
    (ex144 : x144 = (u11 * u59))
    (ex145 : x145 = (x143 + x144))
    (ex146 : x146 = (x91 + x145))
    (ex147 : x147 = (x126 + x142))
    (ex148 : x148 = (x91 + x134))
    (ex149 : x149 = (x147 + x148))
    (ex150 : x150 = (x130 + x146))
    (ex151 : x151 = (x91 + x138))
    (ex152 : x152 = (x150 + x151))
    (ex153 : x153 = (x149 + x152))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g96 : x309 ≤ u48 + ((0:ℕ):ℝ)/2^0)
    (g97 : u48 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g98 : x309 ≤ u49 + ((0:ℕ):ℝ)/2^0)
    (g99 : u49 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g100 : x309 ≤ u50 + ((0:ℕ):ℝ)/2^0)
    (g101 : u50 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g102 : x309 ≤ u51 + ((0:ℕ):ℝ)/2^0)
    (g103 : u51 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g104 : x309 ≤ u52 + ((0:ℕ):ℝ)/2^0)
    (g105 : u52 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g106 : x309 ≤ u53 + ((0:ℕ):ℝ)/2^0)
    (g107 : u53 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g108 : x309 ≤ u54 + ((0:ℕ):ℝ)/2^0)
    (g109 : u54 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g110 : x309 ≤ u55 + ((0:ℕ):ℝ)/2^0)
    (g111 : u55 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g112 : x309 ≤ u56 + ((0:ℕ):ℝ)/2^0)
    (g113 : u56 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g114 : x309 ≤ u57 + ((0:ℕ):ℝ)/2^0)
    (g115 : u57 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g116 : x309 ≤ u58 + ((0:ℕ):ℝ)/2^0)
    (g117 : u58 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g118 : x309 ≤ u59 + ((0:ℕ):ℝ)/2^0)
    (g119 : u59 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-192:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x153 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u48 := by linear_combination g96 - ex309
  have bd7 : u48 ≤ (4:ℝ) := by linear_combination g97 + ex310
  have bd8 : |u48| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x123| ≤ (16:ℝ) := by rw [ex123, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u54 := by linear_combination g108 - ex309
  have bd15 : u54 ≤ (4:ℝ) := by linear_combination g109 + ex310
  have bd16 : |u54| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x124| ≤ (16:ℝ) := by rw [ex124, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x125| ≤ (32:ℝ) := by rw [ex125]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x126| ≤ (32:ℝ) := by rw [ex126]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u52 := by linear_combination g104 - ex309
  have bd26 : u52 ≤ (4:ℝ) := by linear_combination g105 + ex310
  have bd27 : |u52| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x139| ≤ (16:ℝ) := by rw [ex139, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u58 := by linear_combination g116 - ex309
  have bd33 : u58 ≤ (4:ℝ) := by linear_combination g117 + ex310
  have bd34 : |u58| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x140| ≤ (16:ℝ) := by rw [ex140, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x141| ≤ (32:ℝ) := by rw [ex141]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x142| ≤ (32:ℝ) := by rw [ex142]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x147| ≤ (64:ℝ) := by rw [ex147]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u50 := by linear_combination g100 - ex309
  have bd44 : u50 ≤ (4:ℝ) := by linear_combination g101 + ex310
  have bd45 : |u50| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x131| ≤ (16:ℝ) := by rw [ex131, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u56 := by linear_combination g112 - ex309
  have bd51 : u56 ≤ (4:ℝ) := by linear_combination g113 + ex310
  have bd52 : |u56| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x132| ≤ (16:ℝ) := by rw [ex132, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x133| ≤ (32:ℝ) := by rw [ex133]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x134| ≤ (32:ℝ) := by rw [ex134]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x148| ≤ (32:ℝ) := by rw [ex148]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x149| ≤ (96:ℝ) := by rw [ex149]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u49 := by linear_combination g98 - ex309
  have bd63 : u49 ≤ (4:ℝ) := by linear_combination g99 + ex310
  have bd64 : |u49| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x127| ≤ (16:ℝ) := by rw [ex127, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u55 := by linear_combination g110 - ex309
  have bd70 : u55 ≤ (4:ℝ) := by linear_combination g111 + ex310
  have bd71 : |u55| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x128| ≤ (16:ℝ) := by rw [ex128, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x129| ≤ (32:ℝ) := by rw [ex129]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x130| ≤ (32:ℝ) := by rw [ex130]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u53 := by linear_combination g106 - ex309
  have bd79 : u53 ≤ (4:ℝ) := by linear_combination g107 + ex310
  have bd80 : |u53| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x143| ≤ (16:ℝ) := by rw [ex143, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u59 := by linear_combination g118 - ex309
  have bd86 : u59 ≤ (4:ℝ) := by linear_combination g119 + ex310
  have bd87 : |u59| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x144| ≤ (16:ℝ) := by rw [ex144, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x145| ≤ (32:ℝ) := by rw [ex145]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x146| ≤ (32:ℝ) := by rw [ex146]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x150| ≤ (64:ℝ) := by rw [ex150]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u51 := by linear_combination g102 - ex309
  have bd96 : u51 ≤ (4:ℝ) := by linear_combination g103 + ex310
  have bd97 : |u51| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x135| ≤ (16:ℝ) := by rw [ex135, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u57 := by linear_combination g114 - ex309
  have bd103 : u57 ≤ (4:ℝ) := by linear_combination g115 + ex310
  have bd104 : |u57| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x136| ≤ (16:ℝ) := by rw [ex136, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x137| ≤ (32:ℝ) := by rw [ex137]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x138| ≤ (32:ℝ) := by rw [ex138]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x151| ≤ (32:ℝ) := by rw [ex151]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x152| ≤ (96:ℝ) := by rw [ex152]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x153| ≤ (192:ℝ) := by rw [ex153]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans (by rw [ey0]; norm_num) (abs_le.mp bd111).1

/-- wn1 lower bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (-192:ℝ) ≤ (n 1)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 91) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 143) (g.valR s u 144) (g.valR s u 145) (g.valR s u 146) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (g.valR s u 153) (g.valR s u 309) (g.valR s u 310) (-192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 32 123 (.bin .mul 7 55) rfl rfl) (Graph.row wf s u 33 124 (.bin .mul 13 61) rfl rfl) (Graph.row wf s u 34 125 (.bin .add 123 124) rfl rfl) (Graph.row wf s u 35 126 (.bin .add 91 125) rfl rfl) (Graph.row wf s u 36 127 (.bin .mul 8 56) rfl rfl) (Graph.row wf s u 37 128 (.bin .mul 14 62) rfl rfl) (Graph.row wf s u 38 129 (.bin .add 127 128) rfl rfl) (Graph.row wf s u 39 130 (.bin .add 91 129) rfl rfl) (Graph.row wf s u 40 131 (.bin .mul 9 57) rfl rfl) (Graph.row wf s u 41 132 (.bin .mul 15 63) rfl rfl) (Graph.row wf s u 42 133 (.bin .add 131 132) rfl rfl) (Graph.row wf s u 43 134 (.bin .add 91 133) rfl rfl) (Graph.row wf s u 44 135 (.bin .mul 10 58) rfl rfl) (Graph.row wf s u 45 136 (.bin .mul 16 64) rfl rfl) (Graph.row wf s u 46 137 (.bin .add 135 136) rfl rfl) (Graph.row wf s u 47 138 (.bin .add 91 137) rfl rfl) (Graph.row wf s u 48 139 (.bin .mul 11 59) rfl rfl) (Graph.row wf s u 49 140 (.bin .mul 17 65) rfl rfl) (Graph.row wf s u 50 141 (.bin .add 139 140) rfl rfl) (Graph.row wf s u 51 142 (.bin .add 91 141) rfl rfl) (Graph.row wf s u 52 143 (.bin .mul 12 60) rfl rfl) (Graph.row wf s u 53 144 (.bin .mul 18 66) rfl rfl) (Graph.row wf s u 54 145 (.bin .add 143 144) rfl rfl) (Graph.row wf s u 55 146 (.bin .add 91 145) rfl rfl) (Graph.row wf s u 56 147 (.bin .add 126 142) rfl rfl) (Graph.row wf s u 57 148 (.bin .add 91 134) rfl rfl) (Graph.row wf s u 58 149 (.bin .add 147 148) rfl rfl) (Graph.row wf s u 59 150 (.bin .add 130 146) rfl rfl) (Graph.row wf s u 60 151 (.bin .add 91 138) rfl rfl) (Graph.row wf s u 61 152 (.bin .add 150 151) rfl rfl) (Graph.row wf s u 62 153 (.bin .add 149 152) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 96 ⟨.ge, 55, 309⟩ rfl) (h.get 97 ⟨.le, 55, 310⟩ rfl) (h.get 98 ⟨.ge, 56, 309⟩ rfl) (h.get 99 ⟨.le, 56, 310⟩ rfl) (h.get 100 ⟨.ge, 57, 309⟩ rfl) (h.get 101 ⟨.le, 57, 310⟩ rfl) (h.get 102 ⟨.ge, 58, 309⟩ rfl) (h.get 103 ⟨.le, 58, 310⟩ rfl) (h.get 104 ⟨.ge, 59, 309⟩ rfl) (h.get 105 ⟨.le, 59, 310⟩ rfl) (h.get 106 ⟨.ge, 60, 309⟩ rfl) (h.get 107 ⟨.le, 60, 310⟩ rfl) (h.get 108 ⟨.ge, 61, 309⟩ rfl) (h.get 109 ⟨.le, 61, 310⟩ rfl) (h.get 110 ⟨.ge, 62, 309⟩ rfl) (h.get 111 ⟨.le, 62, 310⟩ rfl) (h.get 112 ⟨.ge, 63, 309⟩ rfl) (h.get 113 ⟨.le, 63, 310⟩ rfl) (h.get 114 ⟨.ge, 64, 309⟩ rfl) (h.get 115 ⟨.le, 64, 310⟩ rfl) (h.get 116 ⟨.ge, 65, 309⟩ rfl) (h.get 117 ⟨.le, 65, 310⟩ rfl) (h.get 118 ⟨.ge, 66, 309⟩ rfl) (h.get 119 ⟨.le, 66, 310⟩ rfl) (by norm_num)

theorem core5 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u48 u49 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 x91 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 x144 x145 x146 x147 x148 x149 x150 x151 x152 x153 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex123 : x123 = (u0 * u48))
    (ex124 : x124 = (u6 * u54))
    (ex125 : x125 = (x123 + x124))
    (ex126 : x126 = (x91 + x125))
    (ex127 : x127 = (u1 * u49))
    (ex128 : x128 = (u7 * u55))
    (ex129 : x129 = (x127 + x128))
    (ex130 : x130 = (x91 + x129))
    (ex131 : x131 = (u2 * u50))
    (ex132 : x132 = (u8 * u56))
    (ex133 : x133 = (x131 + x132))
    (ex134 : x134 = (x91 + x133))
    (ex135 : x135 = (u3 * u51))
    (ex136 : x136 = (u9 * u57))
    (ex137 : x137 = (x135 + x136))
    (ex138 : x138 = (x91 + x137))
    (ex139 : x139 = (u4 * u52))
    (ex140 : x140 = (u10 * u58))
    (ex141 : x141 = (x139 + x140))
    (ex142 : x142 = (x91 + x141))
    (ex143 : x143 = (u5 * u53))
    (ex144 : x144 = (u11 * u59))
    (ex145 : x145 = (x143 + x144))
    (ex146 : x146 = (x91 + x145))
    (ex147 : x147 = (x126 + x142))
    (ex148 : x148 = (x91 + x134))
    (ex149 : x149 = (x147 + x148))
    (ex150 : x150 = (x130 + x146))
    (ex151 : x151 = (x91 + x138))
    (ex152 : x152 = (x150 + x151))
    (ex153 : x153 = (x149 + x152))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g96 : x309 ≤ u48 + ((0:ℕ):ℝ)/2^0)
    (g97 : u48 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g98 : x309 ≤ u49 + ((0:ℕ):ℝ)/2^0)
    (g99 : u49 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g100 : x309 ≤ u50 + ((0:ℕ):ℝ)/2^0)
    (g101 : u50 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g102 : x309 ≤ u51 + ((0:ℕ):ℝ)/2^0)
    (g103 : u51 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g104 : x309 ≤ u52 + ((0:ℕ):ℝ)/2^0)
    (g105 : u52 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g106 : x309 ≤ u53 + ((0:ℕ):ℝ)/2^0)
    (g107 : u53 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g108 : x309 ≤ u54 + ((0:ℕ):ℝ)/2^0)
    (g109 : u54 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g110 : x309 ≤ u55 + ((0:ℕ):ℝ)/2^0)
    (g111 : u55 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g112 : x309 ≤ u56 + ((0:ℕ):ℝ)/2^0)
    (g113 : u56 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g114 : x309 ≤ u57 + ((0:ℕ):ℝ)/2^0)
    (g115 : u57 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g116 : x309 ≤ u58 + ((0:ℕ):ℝ)/2^0)
    (g117 : u58 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g118 : x309 ≤ u59 + ((0:ℕ):ℝ)/2^0)
    (g119 : u59 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((192:ℤ):ℝ)/((1:ℕ):ℝ))
    : x153 ≤ y0 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u48 := by linear_combination g96 - ex309
  have bd7 : u48 ≤ (4:ℝ) := by linear_combination g97 + ex310
  have bd8 : |u48| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x123| ≤ (16:ℝ) := by rw [ex123, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u54 := by linear_combination g108 - ex309
  have bd15 : u54 ≤ (4:ℝ) := by linear_combination g109 + ex310
  have bd16 : |u54| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x124| ≤ (16:ℝ) := by rw [ex124, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x125| ≤ (32:ℝ) := by rw [ex125]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x126| ≤ (32:ℝ) := by rw [ex126]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u52 := by linear_combination g104 - ex309
  have bd26 : u52 ≤ (4:ℝ) := by linear_combination g105 + ex310
  have bd27 : |u52| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x139| ≤ (16:ℝ) := by rw [ex139, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u58 := by linear_combination g116 - ex309
  have bd33 : u58 ≤ (4:ℝ) := by linear_combination g117 + ex310
  have bd34 : |u58| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x140| ≤ (16:ℝ) := by rw [ex140, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x141| ≤ (32:ℝ) := by rw [ex141]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x142| ≤ (32:ℝ) := by rw [ex142]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x147| ≤ (64:ℝ) := by rw [ex147]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u50 := by linear_combination g100 - ex309
  have bd44 : u50 ≤ (4:ℝ) := by linear_combination g101 + ex310
  have bd45 : |u50| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x131| ≤ (16:ℝ) := by rw [ex131, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u56 := by linear_combination g112 - ex309
  have bd51 : u56 ≤ (4:ℝ) := by linear_combination g113 + ex310
  have bd52 : |u56| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x132| ≤ (16:ℝ) := by rw [ex132, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x133| ≤ (32:ℝ) := by rw [ex133]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x134| ≤ (32:ℝ) := by rw [ex134]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x148| ≤ (32:ℝ) := by rw [ex148]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x149| ≤ (96:ℝ) := by rw [ex149]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u49 := by linear_combination g98 - ex309
  have bd63 : u49 ≤ (4:ℝ) := by linear_combination g99 + ex310
  have bd64 : |u49| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x127| ≤ (16:ℝ) := by rw [ex127, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u55 := by linear_combination g110 - ex309
  have bd70 : u55 ≤ (4:ℝ) := by linear_combination g111 + ex310
  have bd71 : |u55| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x128| ≤ (16:ℝ) := by rw [ex128, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x129| ≤ (32:ℝ) := by rw [ex129]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x130| ≤ (32:ℝ) := by rw [ex130]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u53 := by linear_combination g106 - ex309
  have bd79 : u53 ≤ (4:ℝ) := by linear_combination g107 + ex310
  have bd80 : |u53| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x143| ≤ (16:ℝ) := by rw [ex143, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u59 := by linear_combination g118 - ex309
  have bd86 : u59 ≤ (4:ℝ) := by linear_combination g119 + ex310
  have bd87 : |u59| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x144| ≤ (16:ℝ) := by rw [ex144, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x145| ≤ (32:ℝ) := by rw [ex145]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x146| ≤ (32:ℝ) := by rw [ex146]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x150| ≤ (64:ℝ) := by rw [ex150]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u51 := by linear_combination g102 - ex309
  have bd96 : u51 ≤ (4:ℝ) := by linear_combination g103 + ex310
  have bd97 : |u51| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x135| ≤ (16:ℝ) := by rw [ex135, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u57 := by linear_combination g114 - ex309
  have bd103 : u57 ≤ (4:ℝ) := by linear_combination g115 + ex310
  have bd104 : |u57| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x136| ≤ (16:ℝ) := by rw [ex136, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x137| ≤ (32:ℝ) := by rw [ex137]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x138| ≤ (32:ℝ) := by rw [ex138]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x151| ≤ (32:ℝ) := by rw [ex151]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x152| ≤ (96:ℝ) := by rw [ex152]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x153| ≤ (192:ℝ) := by rw [ex153]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans ((le_abs_self _).trans bd111) (by rw [ey0]; norm_num)

/-- wn1 upper bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (192:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 91) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 143) (g.valR s u 144) (g.valR s u 145) (g.valR s u 146) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (g.valR s u 153) (g.valR s u 309) (g.valR s u 310) (192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 32 123 (.bin .mul 7 55) rfl rfl) (Graph.row wf s u 33 124 (.bin .mul 13 61) rfl rfl) (Graph.row wf s u 34 125 (.bin .add 123 124) rfl rfl) (Graph.row wf s u 35 126 (.bin .add 91 125) rfl rfl) (Graph.row wf s u 36 127 (.bin .mul 8 56) rfl rfl) (Graph.row wf s u 37 128 (.bin .mul 14 62) rfl rfl) (Graph.row wf s u 38 129 (.bin .add 127 128) rfl rfl) (Graph.row wf s u 39 130 (.bin .add 91 129) rfl rfl) (Graph.row wf s u 40 131 (.bin .mul 9 57) rfl rfl) (Graph.row wf s u 41 132 (.bin .mul 15 63) rfl rfl) (Graph.row wf s u 42 133 (.bin .add 131 132) rfl rfl) (Graph.row wf s u 43 134 (.bin .add 91 133) rfl rfl) (Graph.row wf s u 44 135 (.bin .mul 10 58) rfl rfl) (Graph.row wf s u 45 136 (.bin .mul 16 64) rfl rfl) (Graph.row wf s u 46 137 (.bin .add 135 136) rfl rfl) (Graph.row wf s u 47 138 (.bin .add 91 137) rfl rfl) (Graph.row wf s u 48 139 (.bin .mul 11 59) rfl rfl) (Graph.row wf s u 49 140 (.bin .mul 17 65) rfl rfl) (Graph.row wf s u 50 141 (.bin .add 139 140) rfl rfl) (Graph.row wf s u 51 142 (.bin .add 91 141) rfl rfl) (Graph.row wf s u 52 143 (.bin .mul 12 60) rfl rfl) (Graph.row wf s u 53 144 (.bin .mul 18 66) rfl rfl) (Graph.row wf s u 54 145 (.bin .add 143 144) rfl rfl) (Graph.row wf s u 55 146 (.bin .add 91 145) rfl rfl) (Graph.row wf s u 56 147 (.bin .add 126 142) rfl rfl) (Graph.row wf s u 57 148 (.bin .add 91 134) rfl rfl) (Graph.row wf s u 58 149 (.bin .add 147 148) rfl rfl) (Graph.row wf s u 59 150 (.bin .add 130 146) rfl rfl) (Graph.row wf s u 60 151 (.bin .add 91 138) rfl rfl) (Graph.row wf s u 61 152 (.bin .add 150 151) rfl rfl) (Graph.row wf s u 62 153 (.bin .add 149 152) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 96 ⟨.ge, 55, 309⟩ rfl) (h.get 97 ⟨.le, 55, 310⟩ rfl) (h.get 98 ⟨.ge, 56, 309⟩ rfl) (h.get 99 ⟨.le, 56, 310⟩ rfl) (h.get 100 ⟨.ge, 57, 309⟩ rfl) (h.get 101 ⟨.le, 57, 310⟩ rfl) (h.get 102 ⟨.ge, 58, 309⟩ rfl) (h.get 103 ⟨.le, 58, 310⟩ rfl) (h.get 104 ⟨.ge, 59, 309⟩ rfl) (h.get 105 ⟨.le, 59, 310⟩ rfl) (h.get 106 ⟨.ge, 60, 309⟩ rfl) (h.get 107 ⟨.le, 60, 310⟩ rfl) (h.get 108 ⟨.ge, 61, 309⟩ rfl) (h.get 109 ⟨.le, 61, 310⟩ rfl) (h.get 110 ⟨.ge, 62, 309⟩ rfl) (h.get 111 ⟨.le, 62, 310⟩ rfl) (h.get 112 ⟨.ge, 63, 309⟩ rfl) (h.get 113 ⟨.le, 63, 310⟩ rfl) (h.get 114 ⟨.ge, 64, 309⟩ rfl) (h.get 115 ⟨.le, 64, 310⟩ rfl) (h.get 116 ⟨.ge, 65, 309⟩ rfl) (h.get 117 ⟨.le, 65, 310⟩ rfl) (h.get 118 ⟨.ge, 66, 309⟩ rfl) (h.get 119 ⟨.le, 66, 310⟩ rfl) (by norm_num)

theorem core6 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x154 x155 x156 x157 x158 x159 x160 x161 x162 x163 x164 x165 x166 x167 x168 x169 x170 x171 x172 x173 x174 x175 x176 x177 x178 x179 x180 x181 x182 x183 x184 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex154 : x154 = (u0 * u60))
    (ex155 : x155 = (u6 * u66))
    (ex156 : x156 = (x154 + x155))
    (ex157 : x157 = (x91 + x156))
    (ex158 : x158 = (u1 * u61))
    (ex159 : x159 = (u7 * u67))
    (ex160 : x160 = (x158 + x159))
    (ex161 : x161 = (x91 + x160))
    (ex162 : x162 = (u2 * u62))
    (ex163 : x163 = (u8 * u68))
    (ex164 : x164 = (x162 + x163))
    (ex165 : x165 = (x91 + x164))
    (ex166 : x166 = (u3 * u63))
    (ex167 : x167 = (u9 * u69))
    (ex168 : x168 = (x166 + x167))
    (ex169 : x169 = (x91 + x168))
    (ex170 : x170 = (u4 * u64))
    (ex171 : x171 = (u10 * u70))
    (ex172 : x172 = (x170 + x171))
    (ex173 : x173 = (x91 + x172))
    (ex174 : x174 = (u5 * u65))
    (ex175 : x175 = (u11 * u71))
    (ex176 : x176 = (x174 + x175))
    (ex177 : x177 = (x91 + x176))
    (ex178 : x178 = (x157 + x173))
    (ex179 : x179 = (x91 + x165))
    (ex180 : x180 = (x178 + x179))
    (ex181 : x181 = (x161 + x177))
    (ex182 : x182 = (x91 + x169))
    (ex183 : x183 = (x181 + x182))
    (ex184 : x184 = (x180 + x183))
    (ey0 : y0 = (u0 * u60))
    (ey1 : y1 = (u1 * u61))
    (ey2 : y2 = (u2 * u62))
    (ey3 : y3 = (u3 * u63))
    (ey4 : y4 = (u4 * u64))
    (ey5 : y5 = (u5 * u65))
    (ey6 : y6 = (y0 + y1))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (x184 - y10))
    (ey12 : y12 = (u6 * u66))
    (ey13 : y13 = (u7 * u67))
    (ey14 : y14 = (u8 * u68))
    (ey15 : y15 = (u9 * u69))
    (ey16 : y16 = (u10 * u70))
    (ey17 : y17 = (u11 * u71))
    (ey18 : y18 = (y12 + y13))
    (ey19 : y19 = (y14 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (y16 + y20))
    (ey22 : y22 = (y17 + y21))
    : y11 = y22 := by
  have h48 : x156 = u0*u60 + u6*u66 := by linear_combination ex156 + ex154 + ex155
  have h49 : x160 = u1*u61 + u67*u7 := by linear_combination ex160 + ex158 + ex159
  have h50 : x164 = u2*u62 + u68*u8 := by linear_combination ex164 + ex162 + ex163
  have h51 : x168 = u3*u63 + u69*u9 := by linear_combination ex168 + ex166 + ex167
  have h52 : x172 = u10*u70 + u4*u64 := by linear_combination ex172 + ex170 + ex171
  have h53 : x176 = u11*u71 + u5*u65 := by linear_combination ex176 + ex174 + ex175
  have h54 : x157 = u0*u60 + u6*u66 := by linear_combination ex157 + ex91 + h48
  have h55 : x173 = u10*u70 + u4*u64 := by linear_combination ex173 + ex91 + h52
  have h56 : x178 = u0*u60 + u10*u70 + u4*u64 + u6*u66 := by linear_combination ex178 + h54 + h55
  have h57 : x165 = u2*u62 + u68*u8 := by linear_combination ex165 + ex91 + h50
  have h58 : x179 = u2*u62 + u68*u8 := by linear_combination ex179 + ex91 + h57
  have h59 : x180 = u0*u60 + u10*u70 + u2*u62 + u4*u64 + u6*u66 + u68*u8 := by linear_combination ex180 + h56 + h58
  have h60 : x161 = u1*u61 + u67*u7 := by linear_combination ex161 + ex91 + h49
  have h61 : x177 = u11*u71 + u5*u65 := by linear_combination ex177 + ex91 + h53
  have h62 : x181 = u1*u61 + u11*u71 + u5*u65 + u67*u7 := by linear_combination ex181 + h60 + h61
  have h63 : x169 = u3*u63 + u69*u9 := by linear_combination ex169 + ex91 + h51
  have h64 : x182 = u3*u63 + u69*u9 := by linear_combination ex182 + ex91 + h63
  have h65 : x183 = u1*u61 + u11*u71 + u3*u63 + u5*u65 + u67*u7 + u69*u9 := by linear_combination ex183 + h62 + h64
  have h66 : x184 = u0*u60 + u1*u61 + u10*u70 + u11*u71 + u2*u62 + u3*u63 + u4*u64 + u5*u65 + u6*u66 + u67*u7 + u68*u8 + u69*u9 := by linear_combination ex184 + h59 + h65
  have h67 : y6 = u0*u60 + u1*u61 := by linear_combination ey6 + ey0 + ey1
  have h68 : y7 = u0*u60 + u1*u61 + u2*u62 := by linear_combination ey7 + ey2 + h67
  have h69 : y8 = u0*u60 + u1*u61 + u2*u62 + u3*u63 := by linear_combination ey8 + ey3 + h68
  have h70 : y9 = u0*u60 + u1*u61 + u2*u62 + u3*u63 + u4*u64 := by linear_combination ey9 + ey4 + h69
  have h71 : y10 = u0*u60 + u1*u61 + u2*u62 + u3*u63 + u4*u64 + u5*u65 := by linear_combination ey10 + ey5 + h70
  have h72 : y18 = u6*u66 + u67*u7 := by linear_combination ey18 + ey12 + ey13
  have h73 : y19 = u6*u66 + u67*u7 + u68*u8 := by linear_combination ey19 + ey14 + h72
  have h74 : y20 = u6*u66 + u67*u7 + u68*u8 + u69*u9 := by linear_combination ey20 + ey15 + h73
  have h75 : y21 = u10*u70 + u6*u66 + u67*u7 + u68*u8 + u69*u9 := by linear_combination ey21 + ey16 + h74
  have h76 : y11 = u10*u70 + u11*u71 + u6*u66 + u67*u7 + u68*u8 + u69*u9 := by linear_combination ey11 + h66 - h71
  have h77 : y22 = u10*u70 + u11*u71 + u6*u66 + u67*u7 + u68*u8 + u69*u9 := by linear_combination ey22 + ey17 + h75
  have h78 : y11 = y22 := by linear_combination h76 - h77
  exact h78

/-- wn2 side balance -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 2) - (((u 5) * (u 65)) + (((u 4) * (u 64)) + (((u 3) * (u 63)) + (((u 2) * (u 62)) + (((u 0) * (u 60)) + ((u 1) * (u 61)))))))) = (((u 11) * (u 71)) + (((u 10) * (u 70)) + (((u 9) * (u 69)) + (((u 8) * (u 68)) + (((u 6) * (u 66)) + ((u 7) * (u 67)))))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 5 12 rfl rfl), ← (Graph.input wf s u 65 72 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 64 71 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 63 70 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 62 69 rfl rfl), ← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 60 67 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 61 68 rfl rfl), ← (Graph.input wf s u 11 18 rfl rfl), ← (Graph.input wf s u 71 78 rfl rfl), ← (Graph.input wf s u 10 17 rfl rfl), ← (Graph.input wf s u 70 77 rfl rfl), ← (Graph.input wf s u 9 16 rfl rfl), ← (Graph.input wf s u 69 76 rfl rfl), ← (Graph.input wf s u 8 15 rfl rfl), ← (Graph.input wf s u 68 75 rfl rfl), ← (Graph.input wf s u 6 13 rfl rfl), ← (Graph.input wf s u 66 73 rfl rfl), ← (Graph.input wf s u 7 14 rfl rfl), ← (Graph.input wf s u 67 74 rfl rfl)]
  exact core6 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 154) (g.valR s u 155) (g.valR s u 156) (g.valR s u 157) (g.valR s u 158) (g.valR s u 159) (g.valR s u 160) (g.valR s u 161) (g.valR s u 162) (g.valR s u 163) (g.valR s u 164) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 168) (g.valR s u 169) (g.valR s u 170) (g.valR s u 171) (g.valR s u 172) (g.valR s u 173) (g.valR s u 174) (g.valR s u 175) (g.valR s u 176) (g.valR s u 177) (g.valR s u 178) (g.valR s u 179) (g.valR s u 180) (g.valR s u 181) (g.valR s u 182) (g.valR s u 183) (g.valR s u 184) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 63 154 (.bin .mul 7 67) rfl rfl) (Graph.row wf s u 64 155 (.bin .mul 13 73) rfl rfl) (Graph.row wf s u 65 156 (.bin .add 154 155) rfl rfl) (Graph.row wf s u 66 157 (.bin .add 91 156) rfl rfl) (Graph.row wf s u 67 158 (.bin .mul 8 68) rfl rfl) (Graph.row wf s u 68 159 (.bin .mul 14 74) rfl rfl) (Graph.row wf s u 69 160 (.bin .add 158 159) rfl rfl) (Graph.row wf s u 70 161 (.bin .add 91 160) rfl rfl) (Graph.row wf s u 71 162 (.bin .mul 9 69) rfl rfl) (Graph.row wf s u 72 163 (.bin .mul 15 75) rfl rfl) (Graph.row wf s u 73 164 (.bin .add 162 163) rfl rfl) (Graph.row wf s u 74 165 (.bin .add 91 164) rfl rfl) (Graph.row wf s u 75 166 (.bin .mul 10 70) rfl rfl) (Graph.row wf s u 76 167 (.bin .mul 16 76) rfl rfl) (Graph.row wf s u 77 168 (.bin .add 166 167) rfl rfl) (Graph.row wf s u 78 169 (.bin .add 91 168) rfl rfl) (Graph.row wf s u 79 170 (.bin .mul 11 71) rfl rfl) (Graph.row wf s u 80 171 (.bin .mul 17 77) rfl rfl) (Graph.row wf s u 81 172 (.bin .add 170 171) rfl rfl) (Graph.row wf s u 82 173 (.bin .add 91 172) rfl rfl) (Graph.row wf s u 83 174 (.bin .mul 12 72) rfl rfl) (Graph.row wf s u 84 175 (.bin .mul 18 78) rfl rfl) (Graph.row wf s u 85 176 (.bin .add 174 175) rfl rfl) (Graph.row wf s u 86 177 (.bin .add 91 176) rfl rfl) (Graph.row wf s u 87 178 (.bin .add 157 173) rfl rfl) (Graph.row wf s u 88 179 (.bin .add 91 165) rfl rfl) (Graph.row wf s u 89 180 (.bin .add 178 179) rfl rfl) (Graph.row wf s u 90 181 (.bin .add 161 177) rfl rfl) (Graph.row wf s u 91 182 (.bin .add 91 169) rfl rfl) (Graph.row wf s u 92 183 (.bin .add 181 182) rfl rfl) (Graph.row wf s u 93 184 (.bin .add 180 183) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x154 x155 x156 x157 x158 x159 x160 x161 x162 x163 x164 x165 x166 x167 x168 x169 x170 x171 x172 x173 x174 x175 x176 x177 x178 x179 x180 x181 x182 x183 x184 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex154 : x154 = (u0 * u60))
    (ex155 : x155 = (u6 * u66))
    (ex156 : x156 = (x154 + x155))
    (ex157 : x157 = (x91 + x156))
    (ex158 : x158 = (u1 * u61))
    (ex159 : x159 = (u7 * u67))
    (ex160 : x160 = (x158 + x159))
    (ex161 : x161 = (x91 + x160))
    (ex162 : x162 = (u2 * u62))
    (ex163 : x163 = (u8 * u68))
    (ex164 : x164 = (x162 + x163))
    (ex165 : x165 = (x91 + x164))
    (ex166 : x166 = (u3 * u63))
    (ex167 : x167 = (u9 * u69))
    (ex168 : x168 = (x166 + x167))
    (ex169 : x169 = (x91 + x168))
    (ex170 : x170 = (u4 * u64))
    (ex171 : x171 = (u10 * u70))
    (ex172 : x172 = (x170 + x171))
    (ex173 : x173 = (x91 + x172))
    (ex174 : x174 = (u5 * u65))
    (ex175 : x175 = (u11 * u71))
    (ex176 : x176 = (x174 + x175))
    (ex177 : x177 = (x91 + x176))
    (ex178 : x178 = (x157 + x173))
    (ex179 : x179 = (x91 + x165))
    (ex180 : x180 = (x178 + x179))
    (ex181 : x181 = (x161 + x177))
    (ex182 : x182 = (x91 + x169))
    (ex183 : x183 = (x181 + x182))
    (ex184 : x184 = (x180 + x183))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g120 : x309 ≤ u60 + ((0:ℕ):ℝ)/2^0)
    (g121 : u60 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g122 : x309 ≤ u61 + ((0:ℕ):ℝ)/2^0)
    (g123 : u61 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g124 : x309 ≤ u62 + ((0:ℕ):ℝ)/2^0)
    (g125 : u62 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g126 : x309 ≤ u63 + ((0:ℕ):ℝ)/2^0)
    (g127 : u63 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g128 : x309 ≤ u64 + ((0:ℕ):ℝ)/2^0)
    (g129 : u64 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g130 : x309 ≤ u65 + ((0:ℕ):ℝ)/2^0)
    (g131 : u65 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g132 : x309 ≤ u66 + ((0:ℕ):ℝ)/2^0)
    (g133 : u66 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g134 : x309 ≤ u67 + ((0:ℕ):ℝ)/2^0)
    (g135 : u67 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g136 : x309 ≤ u68 + ((0:ℕ):ℝ)/2^0)
    (g137 : u68 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g138 : x309 ≤ u69 + ((0:ℕ):ℝ)/2^0)
    (g139 : u69 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g140 : x309 ≤ u70 + ((0:ℕ):ℝ)/2^0)
    (g141 : u70 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g142 : x309 ≤ u71 + ((0:ℕ):ℝ)/2^0)
    (g143 : u71 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-192:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x184 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u60 := by linear_combination g120 - ex309
  have bd7 : u60 ≤ (4:ℝ) := by linear_combination g121 + ex310
  have bd8 : |u60| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x154| ≤ (16:ℝ) := by rw [ex154, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u66 := by linear_combination g132 - ex309
  have bd15 : u66 ≤ (4:ℝ) := by linear_combination g133 + ex310
  have bd16 : |u66| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x155| ≤ (16:ℝ) := by rw [ex155, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x156| ≤ (32:ℝ) := by rw [ex156]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x157| ≤ (32:ℝ) := by rw [ex157]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u64 := by linear_combination g128 - ex309
  have bd26 : u64 ≤ (4:ℝ) := by linear_combination g129 + ex310
  have bd27 : |u64| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x170| ≤ (16:ℝ) := by rw [ex170, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u70 := by linear_combination g140 - ex309
  have bd33 : u70 ≤ (4:ℝ) := by linear_combination g141 + ex310
  have bd34 : |u70| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x171| ≤ (16:ℝ) := by rw [ex171, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x172| ≤ (32:ℝ) := by rw [ex172]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x173| ≤ (32:ℝ) := by rw [ex173]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x178| ≤ (64:ℝ) := by rw [ex178]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u62 := by linear_combination g124 - ex309
  have bd44 : u62 ≤ (4:ℝ) := by linear_combination g125 + ex310
  have bd45 : |u62| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x162| ≤ (16:ℝ) := by rw [ex162, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u68 := by linear_combination g136 - ex309
  have bd51 : u68 ≤ (4:ℝ) := by linear_combination g137 + ex310
  have bd52 : |u68| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x163| ≤ (16:ℝ) := by rw [ex163, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x164| ≤ (32:ℝ) := by rw [ex164]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x165| ≤ (32:ℝ) := by rw [ex165]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x179| ≤ (32:ℝ) := by rw [ex179]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x180| ≤ (96:ℝ) := by rw [ex180]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u61 := by linear_combination g122 - ex309
  have bd63 : u61 ≤ (4:ℝ) := by linear_combination g123 + ex310
  have bd64 : |u61| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x158| ≤ (16:ℝ) := by rw [ex158, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u67 := by linear_combination g134 - ex309
  have bd70 : u67 ≤ (4:ℝ) := by linear_combination g135 + ex310
  have bd71 : |u67| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x159| ≤ (16:ℝ) := by rw [ex159, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x160| ≤ (32:ℝ) := by rw [ex160]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x161| ≤ (32:ℝ) := by rw [ex161]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u65 := by linear_combination g130 - ex309
  have bd79 : u65 ≤ (4:ℝ) := by linear_combination g131 + ex310
  have bd80 : |u65| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x174| ≤ (16:ℝ) := by rw [ex174, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u71 := by linear_combination g142 - ex309
  have bd86 : u71 ≤ (4:ℝ) := by linear_combination g143 + ex310
  have bd87 : |u71| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x175| ≤ (16:ℝ) := by rw [ex175, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x176| ≤ (32:ℝ) := by rw [ex176]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x177| ≤ (32:ℝ) := by rw [ex177]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x181| ≤ (64:ℝ) := by rw [ex181]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u63 := by linear_combination g126 - ex309
  have bd96 : u63 ≤ (4:ℝ) := by linear_combination g127 + ex310
  have bd97 : |u63| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x166| ≤ (16:ℝ) := by rw [ex166, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u69 := by linear_combination g138 - ex309
  have bd103 : u69 ≤ (4:ℝ) := by linear_combination g139 + ex310
  have bd104 : |u69| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x167| ≤ (16:ℝ) := by rw [ex167, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x168| ≤ (32:ℝ) := by rw [ex168]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x169| ≤ (32:ℝ) := by rw [ex169]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x182| ≤ (32:ℝ) := by rw [ex182]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x183| ≤ (96:ℝ) := by rw [ex183]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x184| ≤ (192:ℝ) := by rw [ex184]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans (by rw [ey0]; norm_num) (abs_le.mp bd111).1

/-- wn2 lower bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (-192:ℝ) ≤ (n 2)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 154) (g.valR s u 155) (g.valR s u 156) (g.valR s u 157) (g.valR s u 158) (g.valR s u 159) (g.valR s u 160) (g.valR s u 161) (g.valR s u 162) (g.valR s u 163) (g.valR s u 164) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 168) (g.valR s u 169) (g.valR s u 170) (g.valR s u 171) (g.valR s u 172) (g.valR s u 173) (g.valR s u 174) (g.valR s u 175) (g.valR s u 176) (g.valR s u 177) (g.valR s u 178) (g.valR s u 179) (g.valR s u 180) (g.valR s u 181) (g.valR s u 182) (g.valR s u 183) (g.valR s u 184) (g.valR s u 309) (g.valR s u 310) (-192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 63 154 (.bin .mul 7 67) rfl rfl) (Graph.row wf s u 64 155 (.bin .mul 13 73) rfl rfl) (Graph.row wf s u 65 156 (.bin .add 154 155) rfl rfl) (Graph.row wf s u 66 157 (.bin .add 91 156) rfl rfl) (Graph.row wf s u 67 158 (.bin .mul 8 68) rfl rfl) (Graph.row wf s u 68 159 (.bin .mul 14 74) rfl rfl) (Graph.row wf s u 69 160 (.bin .add 158 159) rfl rfl) (Graph.row wf s u 70 161 (.bin .add 91 160) rfl rfl) (Graph.row wf s u 71 162 (.bin .mul 9 69) rfl rfl) (Graph.row wf s u 72 163 (.bin .mul 15 75) rfl rfl) (Graph.row wf s u 73 164 (.bin .add 162 163) rfl rfl) (Graph.row wf s u 74 165 (.bin .add 91 164) rfl rfl) (Graph.row wf s u 75 166 (.bin .mul 10 70) rfl rfl) (Graph.row wf s u 76 167 (.bin .mul 16 76) rfl rfl) (Graph.row wf s u 77 168 (.bin .add 166 167) rfl rfl) (Graph.row wf s u 78 169 (.bin .add 91 168) rfl rfl) (Graph.row wf s u 79 170 (.bin .mul 11 71) rfl rfl) (Graph.row wf s u 80 171 (.bin .mul 17 77) rfl rfl) (Graph.row wf s u 81 172 (.bin .add 170 171) rfl rfl) (Graph.row wf s u 82 173 (.bin .add 91 172) rfl rfl) (Graph.row wf s u 83 174 (.bin .mul 12 72) rfl rfl) (Graph.row wf s u 84 175 (.bin .mul 18 78) rfl rfl) (Graph.row wf s u 85 176 (.bin .add 174 175) rfl rfl) (Graph.row wf s u 86 177 (.bin .add 91 176) rfl rfl) (Graph.row wf s u 87 178 (.bin .add 157 173) rfl rfl) (Graph.row wf s u 88 179 (.bin .add 91 165) rfl rfl) (Graph.row wf s u 89 180 (.bin .add 178 179) rfl rfl) (Graph.row wf s u 90 181 (.bin .add 161 177) rfl rfl) (Graph.row wf s u 91 182 (.bin .add 91 169) rfl rfl) (Graph.row wf s u 92 183 (.bin .add 181 182) rfl rfl) (Graph.row wf s u 93 184 (.bin .add 180 183) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 120 ⟨.ge, 67, 309⟩ rfl) (h.get 121 ⟨.le, 67, 310⟩ rfl) (h.get 122 ⟨.ge, 68, 309⟩ rfl) (h.get 123 ⟨.le, 68, 310⟩ rfl) (h.get 124 ⟨.ge, 69, 309⟩ rfl) (h.get 125 ⟨.le, 69, 310⟩ rfl) (h.get 126 ⟨.ge, 70, 309⟩ rfl) (h.get 127 ⟨.le, 70, 310⟩ rfl) (h.get 128 ⟨.ge, 71, 309⟩ rfl) (h.get 129 ⟨.le, 71, 310⟩ rfl) (h.get 130 ⟨.ge, 72, 309⟩ rfl) (h.get 131 ⟨.le, 72, 310⟩ rfl) (h.get 132 ⟨.ge, 73, 309⟩ rfl) (h.get 133 ⟨.le, 73, 310⟩ rfl) (h.get 134 ⟨.ge, 74, 309⟩ rfl) (h.get 135 ⟨.le, 74, 310⟩ rfl) (h.get 136 ⟨.ge, 75, 309⟩ rfl) (h.get 137 ⟨.le, 75, 310⟩ rfl) (h.get 138 ⟨.ge, 76, 309⟩ rfl) (h.get 139 ⟨.le, 76, 310⟩ rfl) (h.get 140 ⟨.ge, 77, 309⟩ rfl) (h.get 141 ⟨.le, 77, 310⟩ rfl) (h.get 142 ⟨.ge, 78, 309⟩ rfl) (h.get 143 ⟨.le, 78, 310⟩ rfl) (by norm_num)

theorem core8 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x154 x155 x156 x157 x158 x159 x160 x161 x162 x163 x164 x165 x166 x167 x168 x169 x170 x171 x172 x173 x174 x175 x176 x177 x178 x179 x180 x181 x182 x183 x184 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex154 : x154 = (u0 * u60))
    (ex155 : x155 = (u6 * u66))
    (ex156 : x156 = (x154 + x155))
    (ex157 : x157 = (x91 + x156))
    (ex158 : x158 = (u1 * u61))
    (ex159 : x159 = (u7 * u67))
    (ex160 : x160 = (x158 + x159))
    (ex161 : x161 = (x91 + x160))
    (ex162 : x162 = (u2 * u62))
    (ex163 : x163 = (u8 * u68))
    (ex164 : x164 = (x162 + x163))
    (ex165 : x165 = (x91 + x164))
    (ex166 : x166 = (u3 * u63))
    (ex167 : x167 = (u9 * u69))
    (ex168 : x168 = (x166 + x167))
    (ex169 : x169 = (x91 + x168))
    (ex170 : x170 = (u4 * u64))
    (ex171 : x171 = (u10 * u70))
    (ex172 : x172 = (x170 + x171))
    (ex173 : x173 = (x91 + x172))
    (ex174 : x174 = (u5 * u65))
    (ex175 : x175 = (u11 * u71))
    (ex176 : x176 = (x174 + x175))
    (ex177 : x177 = (x91 + x176))
    (ex178 : x178 = (x157 + x173))
    (ex179 : x179 = (x91 + x165))
    (ex180 : x180 = (x178 + x179))
    (ex181 : x181 = (x161 + x177))
    (ex182 : x182 = (x91 + x169))
    (ex183 : x183 = (x181 + x182))
    (ex184 : x184 = (x180 + x183))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g120 : x309 ≤ u60 + ((0:ℕ):ℝ)/2^0)
    (g121 : u60 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g122 : x309 ≤ u61 + ((0:ℕ):ℝ)/2^0)
    (g123 : u61 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g124 : x309 ≤ u62 + ((0:ℕ):ℝ)/2^0)
    (g125 : u62 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g126 : x309 ≤ u63 + ((0:ℕ):ℝ)/2^0)
    (g127 : u63 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g128 : x309 ≤ u64 + ((0:ℕ):ℝ)/2^0)
    (g129 : u64 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g130 : x309 ≤ u65 + ((0:ℕ):ℝ)/2^0)
    (g131 : u65 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g132 : x309 ≤ u66 + ((0:ℕ):ℝ)/2^0)
    (g133 : u66 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g134 : x309 ≤ u67 + ((0:ℕ):ℝ)/2^0)
    (g135 : u67 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g136 : x309 ≤ u68 + ((0:ℕ):ℝ)/2^0)
    (g137 : u68 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g138 : x309 ≤ u69 + ((0:ℕ):ℝ)/2^0)
    (g139 : u69 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g140 : x309 ≤ u70 + ((0:ℕ):ℝ)/2^0)
    (g141 : u70 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g142 : x309 ≤ u71 + ((0:ℕ):ℝ)/2^0)
    (g143 : u71 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((192:ℤ):ℝ)/((1:ℕ):ℝ))
    : x184 ≤ y0 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u60 := by linear_combination g120 - ex309
  have bd7 : u60 ≤ (4:ℝ) := by linear_combination g121 + ex310
  have bd8 : |u60| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x154| ≤ (16:ℝ) := by rw [ex154, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u66 := by linear_combination g132 - ex309
  have bd15 : u66 ≤ (4:ℝ) := by linear_combination g133 + ex310
  have bd16 : |u66| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x155| ≤ (16:ℝ) := by rw [ex155, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x156| ≤ (32:ℝ) := by rw [ex156]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x157| ≤ (32:ℝ) := by rw [ex157]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u64 := by linear_combination g128 - ex309
  have bd26 : u64 ≤ (4:ℝ) := by linear_combination g129 + ex310
  have bd27 : |u64| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x170| ≤ (16:ℝ) := by rw [ex170, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u70 := by linear_combination g140 - ex309
  have bd33 : u70 ≤ (4:ℝ) := by linear_combination g141 + ex310
  have bd34 : |u70| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x171| ≤ (16:ℝ) := by rw [ex171, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x172| ≤ (32:ℝ) := by rw [ex172]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x173| ≤ (32:ℝ) := by rw [ex173]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x178| ≤ (64:ℝ) := by rw [ex178]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u62 := by linear_combination g124 - ex309
  have bd44 : u62 ≤ (4:ℝ) := by linear_combination g125 + ex310
  have bd45 : |u62| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x162| ≤ (16:ℝ) := by rw [ex162, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u68 := by linear_combination g136 - ex309
  have bd51 : u68 ≤ (4:ℝ) := by linear_combination g137 + ex310
  have bd52 : |u68| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x163| ≤ (16:ℝ) := by rw [ex163, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x164| ≤ (32:ℝ) := by rw [ex164]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x165| ≤ (32:ℝ) := by rw [ex165]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x179| ≤ (32:ℝ) := by rw [ex179]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x180| ≤ (96:ℝ) := by rw [ex180]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u61 := by linear_combination g122 - ex309
  have bd63 : u61 ≤ (4:ℝ) := by linear_combination g123 + ex310
  have bd64 : |u61| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x158| ≤ (16:ℝ) := by rw [ex158, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u67 := by linear_combination g134 - ex309
  have bd70 : u67 ≤ (4:ℝ) := by linear_combination g135 + ex310
  have bd71 : |u67| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x159| ≤ (16:ℝ) := by rw [ex159, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x160| ≤ (32:ℝ) := by rw [ex160]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x161| ≤ (32:ℝ) := by rw [ex161]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u65 := by linear_combination g130 - ex309
  have bd79 : u65 ≤ (4:ℝ) := by linear_combination g131 + ex310
  have bd80 : |u65| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x174| ≤ (16:ℝ) := by rw [ex174, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u71 := by linear_combination g142 - ex309
  have bd86 : u71 ≤ (4:ℝ) := by linear_combination g143 + ex310
  have bd87 : |u71| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x175| ≤ (16:ℝ) := by rw [ex175, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x176| ≤ (32:ℝ) := by rw [ex176]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x177| ≤ (32:ℝ) := by rw [ex177]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x181| ≤ (64:ℝ) := by rw [ex181]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u63 := by linear_combination g126 - ex309
  have bd96 : u63 ≤ (4:ℝ) := by linear_combination g127 + ex310
  have bd97 : |u63| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x166| ≤ (16:ℝ) := by rw [ex166, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u69 := by linear_combination g138 - ex309
  have bd103 : u69 ≤ (4:ℝ) := by linear_combination g139 + ex310
  have bd104 : |u69| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x167| ≤ (16:ℝ) := by rw [ex167, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x168| ≤ (32:ℝ) := by rw [ex168]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x169| ≤ (32:ℝ) := by rw [ex169]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x182| ≤ (32:ℝ) := by rw [ex182]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x183| ≤ (96:ℝ) := by rw [ex183]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x184| ≤ (192:ℝ) := by rw [ex184]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans ((le_abs_self _).trans bd111) (by rw [ey0]; norm_num)

/-- wn2 upper bound -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (192:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 154) (g.valR s u 155) (g.valR s u 156) (g.valR s u 157) (g.valR s u 158) (g.valR s u 159) (g.valR s u 160) (g.valR s u 161) (g.valR s u 162) (g.valR s u 163) (g.valR s u 164) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 168) (g.valR s u 169) (g.valR s u 170) (g.valR s u 171) (g.valR s u 172) (g.valR s u 173) (g.valR s u 174) (g.valR s u 175) (g.valR s u 176) (g.valR s u 177) (g.valR s u 178) (g.valR s u 179) (g.valR s u 180) (g.valR s u 181) (g.valR s u 182) (g.valR s u 183) (g.valR s u 184) (g.valR s u 309) (g.valR s u 310) (192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 63 154 (.bin .mul 7 67) rfl rfl) (Graph.row wf s u 64 155 (.bin .mul 13 73) rfl rfl) (Graph.row wf s u 65 156 (.bin .add 154 155) rfl rfl) (Graph.row wf s u 66 157 (.bin .add 91 156) rfl rfl) (Graph.row wf s u 67 158 (.bin .mul 8 68) rfl rfl) (Graph.row wf s u 68 159 (.bin .mul 14 74) rfl rfl) (Graph.row wf s u 69 160 (.bin .add 158 159) rfl rfl) (Graph.row wf s u 70 161 (.bin .add 91 160) rfl rfl) (Graph.row wf s u 71 162 (.bin .mul 9 69) rfl rfl) (Graph.row wf s u 72 163 (.bin .mul 15 75) rfl rfl) (Graph.row wf s u 73 164 (.bin .add 162 163) rfl rfl) (Graph.row wf s u 74 165 (.bin .add 91 164) rfl rfl) (Graph.row wf s u 75 166 (.bin .mul 10 70) rfl rfl) (Graph.row wf s u 76 167 (.bin .mul 16 76) rfl rfl) (Graph.row wf s u 77 168 (.bin .add 166 167) rfl rfl) (Graph.row wf s u 78 169 (.bin .add 91 168) rfl rfl) (Graph.row wf s u 79 170 (.bin .mul 11 71) rfl rfl) (Graph.row wf s u 80 171 (.bin .mul 17 77) rfl rfl) (Graph.row wf s u 81 172 (.bin .add 170 171) rfl rfl) (Graph.row wf s u 82 173 (.bin .add 91 172) rfl rfl) (Graph.row wf s u 83 174 (.bin .mul 12 72) rfl rfl) (Graph.row wf s u 84 175 (.bin .mul 18 78) rfl rfl) (Graph.row wf s u 85 176 (.bin .add 174 175) rfl rfl) (Graph.row wf s u 86 177 (.bin .add 91 176) rfl rfl) (Graph.row wf s u 87 178 (.bin .add 157 173) rfl rfl) (Graph.row wf s u 88 179 (.bin .add 91 165) rfl rfl) (Graph.row wf s u 89 180 (.bin .add 178 179) rfl rfl) (Graph.row wf s u 90 181 (.bin .add 161 177) rfl rfl) (Graph.row wf s u 91 182 (.bin .add 91 169) rfl rfl) (Graph.row wf s u 92 183 (.bin .add 181 182) rfl rfl) (Graph.row wf s u 93 184 (.bin .add 180 183) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 120 ⟨.ge, 67, 309⟩ rfl) (h.get 121 ⟨.le, 67, 310⟩ rfl) (h.get 122 ⟨.ge, 68, 309⟩ rfl) (h.get 123 ⟨.le, 68, 310⟩ rfl) (h.get 124 ⟨.ge, 69, 309⟩ rfl) (h.get 125 ⟨.le, 69, 310⟩ rfl) (h.get 126 ⟨.ge, 70, 309⟩ rfl) (h.get 127 ⟨.le, 70, 310⟩ rfl) (h.get 128 ⟨.ge, 71, 309⟩ rfl) (h.get 129 ⟨.le, 71, 310⟩ rfl) (h.get 130 ⟨.ge, 72, 309⟩ rfl) (h.get 131 ⟨.le, 72, 310⟩ rfl) (h.get 132 ⟨.ge, 73, 309⟩ rfl) (h.get 133 ⟨.le, 73, 310⟩ rfl) (h.get 134 ⟨.ge, 74, 309⟩ rfl) (h.get 135 ⟨.le, 74, 310⟩ rfl) (h.get 136 ⟨.ge, 75, 309⟩ rfl) (h.get 137 ⟨.le, 75, 310⟩ rfl) (h.get 138 ⟨.ge, 76, 309⟩ rfl) (h.get 139 ⟨.le, 76, 310⟩ rfl) (h.get 140 ⟨.ge, 77, 309⟩ rfl) (h.get 141 ⟨.le, 77, 310⟩ rfl) (h.get 142 ⟨.ge, 78, 309⟩ rfl) (h.get 143 ⟨.le, 78, 310⟩ rfl) (by norm_num)

theorem core9 (u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u48 u49 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 x91 x185 x186 x187 x188 x189 x190 x191 x192 x193 x194 x195 x196 x197 x198 x199 x200 x201 x202 x203 x204 x205 x206 x207 x208 x209 x210 x211 x212 x213 x214 x215 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex185 : x185 = (u12 * u48))
    (ex186 : x186 = (u18 * u54))
    (ex187 : x187 = (x185 + x186))
    (ex188 : x188 = (x91 + x187))
    (ex189 : x189 = (u13 * u49))
    (ex190 : x190 = (u19 * u55))
    (ex191 : x191 = (x189 + x190))
    (ex192 : x192 = (x91 + x191))
    (ex193 : x193 = (u14 * u50))
    (ex194 : x194 = (u20 * u56))
    (ex195 : x195 = (x193 + x194))
    (ex196 : x196 = (x91 + x195))
    (ex197 : x197 = (u15 * u51))
    (ex198 : x198 = (u21 * u57))
    (ex199 : x199 = (x197 + x198))
    (ex200 : x200 = (x91 + x199))
    (ex201 : x201 = (u16 * u52))
    (ex202 : x202 = (u22 * u58))
    (ex203 : x203 = (x201 + x202))
    (ex204 : x204 = (x91 + x203))
    (ex205 : x205 = (u17 * u53))
    (ex206 : x206 = (u23 * u59))
    (ex207 : x207 = (x205 + x206))
    (ex208 : x208 = (x91 + x207))
    (ex209 : x209 = (x188 + x204))
    (ex210 : x210 = (x91 + x196))
    (ex211 : x211 = (x209 + x210))
    (ex212 : x212 = (x192 + x208))
    (ex213 : x213 = (x91 + x200))
    (ex214 : x214 = (x212 + x213))
    (ex215 : x215 = (x211 + x214))
    (ey0 : y0 = (u12 * u48))
    (ey1 : y1 = (u13 * u49))
    (ey2 : y2 = (u14 * u50))
    (ey3 : y3 = (u15 * u51))
    (ey4 : y4 = (u16 * u52))
    (ey5 : y5 = (u17 * u53))
    (ey6 : y6 = (y0 + y1))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (x215 - y10))
    (ey12 : y12 = (u18 * u54))
    (ey13 : y13 = (u19 * u55))
    (ey14 : y14 = (u20 * u56))
    (ey15 : y15 = (u21 * u57))
    (ey16 : y16 = (u22 * u58))
    (ey17 : y17 = (u23 * u59))
    (ey18 : y18 = (y12 + y13))
    (ey19 : y19 = (y14 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (y16 + y20))
    (ey22 : y22 = (y17 + y21))
    : y11 = y22 := by
  have h48 : x187 = u12*u48 + u18*u54 := by linear_combination ex187 + ex185 + ex186
  have h49 : x191 = u13*u49 + u19*u55 := by linear_combination ex191 + ex189 + ex190
  have h50 : x195 = u14*u50 + u20*u56 := by linear_combination ex195 + ex193 + ex194
  have h51 : x199 = u15*u51 + u21*u57 := by linear_combination ex199 + ex197 + ex198
  have h52 : x203 = u16*u52 + u22*u58 := by linear_combination ex203 + ex201 + ex202
  have h53 : x207 = u17*u53 + u23*u59 := by linear_combination ex207 + ex205 + ex206
  have h54 : x188 = u12*u48 + u18*u54 := by linear_combination ex188 + ex91 + h48
  have h55 : x204 = u16*u52 + u22*u58 := by linear_combination ex204 + ex91 + h52
  have h56 : x209 = u12*u48 + u16*u52 + u18*u54 + u22*u58 := by linear_combination ex209 + h54 + h55
  have h57 : x196 = u14*u50 + u20*u56 := by linear_combination ex196 + ex91 + h50
  have h58 : x210 = u14*u50 + u20*u56 := by linear_combination ex210 + ex91 + h57
  have h59 : x211 = u12*u48 + u14*u50 + u16*u52 + u18*u54 + u20*u56 + u22*u58 := by linear_combination ex211 + h56 + h58
  have h60 : x192 = u13*u49 + u19*u55 := by linear_combination ex192 + ex91 + h49
  have h61 : x208 = u17*u53 + u23*u59 := by linear_combination ex208 + ex91 + h53
  have h62 : x212 = u13*u49 + u17*u53 + u19*u55 + u23*u59 := by linear_combination ex212 + h60 + h61
  have h63 : x200 = u15*u51 + u21*u57 := by linear_combination ex200 + ex91 + h51
  have h64 : x213 = u15*u51 + u21*u57 := by linear_combination ex213 + ex91 + h63
  have h65 : x214 = u13*u49 + u15*u51 + u17*u53 + u19*u55 + u21*u57 + u23*u59 := by linear_combination ex214 + h62 + h64
  have h66 : x215 = u12*u48 + u13*u49 + u14*u50 + u15*u51 + u16*u52 + u17*u53 + u18*u54 + u19*u55 + u20*u56 + u21*u57 + u22*u58 + u23*u59 := by linear_combination ex215 + h59 + h65
  have h67 : y6 = u12*u48 + u13*u49 := by linear_combination ey6 + ey0 + ey1
  have h68 : y7 = u12*u48 + u13*u49 + u14*u50 := by linear_combination ey7 + ey2 + h67
  have h69 : y8 = u12*u48 + u13*u49 + u14*u50 + u15*u51 := by linear_combination ey8 + ey3 + h68
  have h70 : y9 = u12*u48 + u13*u49 + u14*u50 + u15*u51 + u16*u52 := by linear_combination ey9 + ey4 + h69
  have h71 : y10 = u12*u48 + u13*u49 + u14*u50 + u15*u51 + u16*u52 + u17*u53 := by linear_combination ey10 + ey5 + h70
  have h72 : y18 = u18*u54 + u19*u55 := by linear_combination ey18 + ey12 + ey13
  have h73 : y19 = u18*u54 + u19*u55 + u20*u56 := by linear_combination ey19 + ey14 + h72
  have h74 : y20 = u18*u54 + u19*u55 + u20*u56 + u21*u57 := by linear_combination ey20 + ey15 + h73
  have h75 : y21 = u18*u54 + u19*u55 + u20*u56 + u21*u57 + u22*u58 := by linear_combination ey21 + ey16 + h74
  have h76 : y11 = u18*u54 + u19*u55 + u20*u56 + u21*u57 + u22*u58 + u23*u59 := by linear_combination ey11 + h66 - h71
  have h77 : y22 = u18*u54 + u19*u55 + u20*u56 + u21*u57 + u22*u58 + u23*u59 := by linear_combination ey22 + ey17 + h75
  have h78 : y11 = y22 := by linear_combination h76 - h77
  exact h78

/-- w11 side balance -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((n 3) - (((u 17) * (u 53)) + (((u 16) * (u 52)) + (((u 15) * (u 51)) + (((u 14) * (u 50)) + (((u 12) * (u 48)) + ((u 13) * (u 49)))))))) = (((u 23) * (u 59)) + (((u 22) * (u 58)) + (((u 21) * (u 57)) + (((u 20) * (u 56)) + (((u 18) * (u 54)) + ((u 19) * (u 55)))))))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 17 24 rfl rfl), ← (Graph.input wf s u 53 60 rfl rfl), ← (Graph.input wf s u 16 23 rfl rfl), ← (Graph.input wf s u 52 59 rfl rfl), ← (Graph.input wf s u 15 22 rfl rfl), ← (Graph.input wf s u 51 58 rfl rfl), ← (Graph.input wf s u 14 21 rfl rfl), ← (Graph.input wf s u 50 57 rfl rfl), ← (Graph.input wf s u 12 19 rfl rfl), ← (Graph.input wf s u 48 55 rfl rfl), ← (Graph.input wf s u 13 20 rfl rfl), ← (Graph.input wf s u 49 56 rfl rfl), ← (Graph.input wf s u 23 30 rfl rfl), ← (Graph.input wf s u 59 66 rfl rfl), ← (Graph.input wf s u 22 29 rfl rfl), ← (Graph.input wf s u 58 65 rfl rfl), ← (Graph.input wf s u 21 28 rfl rfl), ← (Graph.input wf s u 57 64 rfl rfl), ← (Graph.input wf s u 20 27 rfl rfl), ← (Graph.input wf s u 56 63 rfl rfl), ← (Graph.input wf s u 18 25 rfl rfl), ← (Graph.input wf s u 54 61 rfl rfl), ← (Graph.input wf s u 19 26 rfl rfl), ← (Graph.input wf s u 55 62 rfl rfl)]
  exact core9 (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 91) (g.valR s u 185) (g.valR s u 186) (g.valR s u 187) (g.valR s u 188) (g.valR s u 189) (g.valR s u 190) (g.valR s u 191) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 195) (g.valR s u 196) (g.valR s u 197) (g.valR s u 198) (g.valR s u 199) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 203) (g.valR s u 204) (g.valR s u 205) (g.valR s u 206) (g.valR s u 207) (g.valR s u 208) (g.valR s u 209) (g.valR s u 210) (g.valR s u 211) (g.valR s u 212) (g.valR s u 213) (g.valR s u 214) (g.valR s u 215) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 94 185 (.bin .mul 19 55) rfl rfl) (Graph.row wf s u 95 186 (.bin .mul 25 61) rfl rfl) (Graph.row wf s u 96 187 (.bin .add 185 186) rfl rfl) (Graph.row wf s u 97 188 (.bin .add 91 187) rfl rfl) (Graph.row wf s u 98 189 (.bin .mul 20 56) rfl rfl) (Graph.row wf s u 99 190 (.bin .mul 26 62) rfl rfl) (Graph.row wf s u 100 191 (.bin .add 189 190) rfl rfl) (Graph.row wf s u 101 192 (.bin .add 91 191) rfl rfl) (Graph.row wf s u 102 193 (.bin .mul 21 57) rfl rfl) (Graph.row wf s u 103 194 (.bin .mul 27 63) rfl rfl) (Graph.row wf s u 104 195 (.bin .add 193 194) rfl rfl) (Graph.row wf s u 105 196 (.bin .add 91 195) rfl rfl) (Graph.row wf s u 106 197 (.bin .mul 22 58) rfl rfl) (Graph.row wf s u 107 198 (.bin .mul 28 64) rfl rfl) (Graph.row wf s u 108 199 (.bin .add 197 198) rfl rfl) (Graph.row wf s u 109 200 (.bin .add 91 199) rfl rfl) (Graph.row wf s u 110 201 (.bin .mul 23 59) rfl rfl) (Graph.row wf s u 111 202 (.bin .mul 29 65) rfl rfl) (Graph.row wf s u 112 203 (.bin .add 201 202) rfl rfl) (Graph.row wf s u 113 204 (.bin .add 91 203) rfl rfl) (Graph.row wf s u 114 205 (.bin .mul 24 60) rfl rfl) (Graph.row wf s u 115 206 (.bin .mul 30 66) rfl rfl) (Graph.row wf s u 116 207 (.bin .add 205 206) rfl rfl) (Graph.row wf s u 117 208 (.bin .add 91 207) rfl rfl) (Graph.row wf s u 118 209 (.bin .add 188 204) rfl rfl) (Graph.row wf s u 119 210 (.bin .add 91 196) rfl rfl) (Graph.row wf s u 120 211 (.bin .add 209 210) rfl rfl) (Graph.row wf s u 121 212 (.bin .add 192 208) rfl rfl) (Graph.row wf s u 122 213 (.bin .add 91 200) rfl rfl) (Graph.row wf s u 123 214 (.bin .add 212 213) rfl rfl) (Graph.row wf s u 124 215 (.bin .add 211 214) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core10 (u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u48 u49 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 x91 x185 x186 x187 x188 x189 x190 x191 x192 x193 x194 x195 x196 x197 x198 x199 x200 x201 x202 x203 x204 x205 x206 x207 x208 x209 x210 x211 x212 x213 x214 x215 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex185 : x185 = (u12 * u48))
    (ex186 : x186 = (u18 * u54))
    (ex187 : x187 = (x185 + x186))
    (ex188 : x188 = (x91 + x187))
    (ex189 : x189 = (u13 * u49))
    (ex190 : x190 = (u19 * u55))
    (ex191 : x191 = (x189 + x190))
    (ex192 : x192 = (x91 + x191))
    (ex193 : x193 = (u14 * u50))
    (ex194 : x194 = (u20 * u56))
    (ex195 : x195 = (x193 + x194))
    (ex196 : x196 = (x91 + x195))
    (ex197 : x197 = (u15 * u51))
    (ex198 : x198 = (u21 * u57))
    (ex199 : x199 = (x197 + x198))
    (ex200 : x200 = (x91 + x199))
    (ex201 : x201 = (u16 * u52))
    (ex202 : x202 = (u22 * u58))
    (ex203 : x203 = (x201 + x202))
    (ex204 : x204 = (x91 + x203))
    (ex205 : x205 = (u17 * u53))
    (ex206 : x206 = (u23 * u59))
    (ex207 : x207 = (x205 + x206))
    (ex208 : x208 = (x91 + x207))
    (ex209 : x209 = (x188 + x204))
    (ex210 : x210 = (x91 + x196))
    (ex211 : x211 = (x209 + x210))
    (ex212 : x212 = (x192 + x208))
    (ex213 : x213 = (x91 + x200))
    (ex214 : x214 = (x212 + x213))
    (ex215 : x215 = (x211 + x214))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x309 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g26 : x309 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g28 : x309 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g29 : u14 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g30 : x309 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g31 : u15 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g32 : x309 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g33 : u16 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g34 : x309 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g35 : u17 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g36 : x309 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g37 : u18 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g38 : x309 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g39 : u19 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g40 : x309 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g41 : u20 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g42 : x309 ≤ u21 + ((0:ℕ):ℝ)/2^0)
    (g43 : u21 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g44 : x309 ≤ u22 + ((0:ℕ):ℝ)/2^0)
    (g45 : u22 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g46 : x309 ≤ u23 + ((0:ℕ):ℝ)/2^0)
    (g47 : u23 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g96 : x309 ≤ u48 + ((0:ℕ):ℝ)/2^0)
    (g97 : u48 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g98 : x309 ≤ u49 + ((0:ℕ):ℝ)/2^0)
    (g99 : u49 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g100 : x309 ≤ u50 + ((0:ℕ):ℝ)/2^0)
    (g101 : u50 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g102 : x309 ≤ u51 + ((0:ℕ):ℝ)/2^0)
    (g103 : u51 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g104 : x309 ≤ u52 + ((0:ℕ):ℝ)/2^0)
    (g105 : u52 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g106 : x309 ≤ u53 + ((0:ℕ):ℝ)/2^0)
    (g107 : u53 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g108 : x309 ≤ u54 + ((0:ℕ):ℝ)/2^0)
    (g109 : u54 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g110 : x309 ≤ u55 + ((0:ℕ):ℝ)/2^0)
    (g111 : u55 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g112 : x309 ≤ u56 + ((0:ℕ):ℝ)/2^0)
    (g113 : u56 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g114 : x309 ≤ u57 + ((0:ℕ):ℝ)/2^0)
    (g115 : u57 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g116 : x309 ≤ u58 + ((0:ℕ):ℝ)/2^0)
    (g117 : u58 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g118 : x309 ≤ u59 + ((0:ℕ):ℝ)/2^0)
    (g119 : u59 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-192:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x215 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u12 := by linear_combination g24 - ex309
  have bd2 : u12 ≤ (4:ℝ) := by linear_combination g25 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u12| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u48 := by linear_combination g96 - ex309
  have bd7 : u48 ≤ (4:ℝ) := by linear_combination g97 + ex310
  have bd8 : |u48| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x185| ≤ (16:ℝ) := by rw [ex185, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u18 := by linear_combination g36 - ex309
  have bd12 : u18 ≤ (4:ℝ) := by linear_combination g37 + ex310
  have bd13 : |u18| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u54 := by linear_combination g108 - ex309
  have bd15 : u54 ≤ (4:ℝ) := by linear_combination g109 + ex310
  have bd16 : |u54| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x186| ≤ (16:ℝ) := by rw [ex186, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x187| ≤ (32:ℝ) := by rw [ex187]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x188| ≤ (32:ℝ) := by rw [ex188]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u16 := by linear_combination g32 - ex309
  have bd23 : u16 ≤ (4:ℝ) := by linear_combination g33 + ex310
  have bd24 : |u16| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u52 := by linear_combination g104 - ex309
  have bd26 : u52 ≤ (4:ℝ) := by linear_combination g105 + ex310
  have bd27 : |u52| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x201| ≤ (16:ℝ) := by rw [ex201, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u22 := by linear_combination g44 - ex309
  have bd30 : u22 ≤ (4:ℝ) := by linear_combination g45 + ex310
  have bd31 : |u22| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u58 := by linear_combination g116 - ex309
  have bd33 : u58 ≤ (4:ℝ) := by linear_combination g117 + ex310
  have bd34 : |u58| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x202| ≤ (16:ℝ) := by rw [ex202, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x203| ≤ (32:ℝ) := by rw [ex203]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x204| ≤ (32:ℝ) := by rw [ex204]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x209| ≤ (64:ℝ) := by rw [ex209]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u14 := by linear_combination g28 - ex309
  have bd41 : u14 ≤ (4:ℝ) := by linear_combination g29 + ex310
  have bd42 : |u14| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u50 := by linear_combination g100 - ex309
  have bd44 : u50 ≤ (4:ℝ) := by linear_combination g101 + ex310
  have bd45 : |u50| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x193| ≤ (16:ℝ) := by rw [ex193, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u20 := by linear_combination g40 - ex309
  have bd48 : u20 ≤ (4:ℝ) := by linear_combination g41 + ex310
  have bd49 : |u20| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u56 := by linear_combination g112 - ex309
  have bd51 : u56 ≤ (4:ℝ) := by linear_combination g113 + ex310
  have bd52 : |u56| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x194| ≤ (16:ℝ) := by rw [ex194, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x195| ≤ (32:ℝ) := by rw [ex195]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x196| ≤ (32:ℝ) := by rw [ex196]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x210| ≤ (32:ℝ) := by rw [ex210]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x211| ≤ (96:ℝ) := by rw [ex211]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u13 := by linear_combination g26 - ex309
  have bd60 : u13 ≤ (4:ℝ) := by linear_combination g27 + ex310
  have bd61 : |u13| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u49 := by linear_combination g98 - ex309
  have bd63 : u49 ≤ (4:ℝ) := by linear_combination g99 + ex310
  have bd64 : |u49| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x189| ≤ (16:ℝ) := by rw [ex189, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u19 := by linear_combination g38 - ex309
  have bd67 : u19 ≤ (4:ℝ) := by linear_combination g39 + ex310
  have bd68 : |u19| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u55 := by linear_combination g110 - ex309
  have bd70 : u55 ≤ (4:ℝ) := by linear_combination g111 + ex310
  have bd71 : |u55| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x190| ≤ (16:ℝ) := by rw [ex190, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x191| ≤ (32:ℝ) := by rw [ex191]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x192| ≤ (32:ℝ) := by rw [ex192]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u17 := by linear_combination g34 - ex309
  have bd76 : u17 ≤ (4:ℝ) := by linear_combination g35 + ex310
  have bd77 : |u17| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u53 := by linear_combination g106 - ex309
  have bd79 : u53 ≤ (4:ℝ) := by linear_combination g107 + ex310
  have bd80 : |u53| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x205| ≤ (16:ℝ) := by rw [ex205, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u23 := by linear_combination g46 - ex309
  have bd83 : u23 ≤ (4:ℝ) := by linear_combination g47 + ex310
  have bd84 : |u23| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u59 := by linear_combination g118 - ex309
  have bd86 : u59 ≤ (4:ℝ) := by linear_combination g119 + ex310
  have bd87 : |u59| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x206| ≤ (16:ℝ) := by rw [ex206, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x207| ≤ (32:ℝ) := by rw [ex207]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x208| ≤ (32:ℝ) := by rw [ex208]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x212| ≤ (64:ℝ) := by rw [ex212]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u15 := by linear_combination g30 - ex309
  have bd93 : u15 ≤ (4:ℝ) := by linear_combination g31 + ex310
  have bd94 : |u15| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u51 := by linear_combination g102 - ex309
  have bd96 : u51 ≤ (4:ℝ) := by linear_combination g103 + ex310
  have bd97 : |u51| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x197| ≤ (16:ℝ) := by rw [ex197, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u21 := by linear_combination g42 - ex309
  have bd100 : u21 ≤ (4:ℝ) := by linear_combination g43 + ex310
  have bd101 : |u21| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u57 := by linear_combination g114 - ex309
  have bd103 : u57 ≤ (4:ℝ) := by linear_combination g115 + ex310
  have bd104 : |u57| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x198| ≤ (16:ℝ) := by rw [ex198, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x199| ≤ (32:ℝ) := by rw [ex199]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x200| ≤ (32:ℝ) := by rw [ex200]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x213| ≤ (32:ℝ) := by rw [ex213]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x214| ≤ (96:ℝ) := by rw [ex214]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x215| ≤ (192:ℝ) := by rw [ex215]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans (by rw [ey0]; norm_num) (abs_le.mp bd111).1

/-- w11 lower bound -/
def Fact10 (s u n : Nat → ℝ) : Prop := (-192:ℝ) ≤ (n 3)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  exact core10 (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 91) (g.valR s u 185) (g.valR s u 186) (g.valR s u 187) (g.valR s u 188) (g.valR s u 189) (g.valR s u 190) (g.valR s u 191) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 195) (g.valR s u 196) (g.valR s u 197) (g.valR s u 198) (g.valR s u 199) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 203) (g.valR s u 204) (g.valR s u 205) (g.valR s u 206) (g.valR s u 207) (g.valR s u 208) (g.valR s u 209) (g.valR s u 210) (g.valR s u 211) (g.valR s u 212) (g.valR s u 213) (g.valR s u 214) (g.valR s u 215) (g.valR s u 309) (g.valR s u 310) (-192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 94 185 (.bin .mul 19 55) rfl rfl) (Graph.row wf s u 95 186 (.bin .mul 25 61) rfl rfl) (Graph.row wf s u 96 187 (.bin .add 185 186) rfl rfl) (Graph.row wf s u 97 188 (.bin .add 91 187) rfl rfl) (Graph.row wf s u 98 189 (.bin .mul 20 56) rfl rfl) (Graph.row wf s u 99 190 (.bin .mul 26 62) rfl rfl) (Graph.row wf s u 100 191 (.bin .add 189 190) rfl rfl) (Graph.row wf s u 101 192 (.bin .add 91 191) rfl rfl) (Graph.row wf s u 102 193 (.bin .mul 21 57) rfl rfl) (Graph.row wf s u 103 194 (.bin .mul 27 63) rfl rfl) (Graph.row wf s u 104 195 (.bin .add 193 194) rfl rfl) (Graph.row wf s u 105 196 (.bin .add 91 195) rfl rfl) (Graph.row wf s u 106 197 (.bin .mul 22 58) rfl rfl) (Graph.row wf s u 107 198 (.bin .mul 28 64) rfl rfl) (Graph.row wf s u 108 199 (.bin .add 197 198) rfl rfl) (Graph.row wf s u 109 200 (.bin .add 91 199) rfl rfl) (Graph.row wf s u 110 201 (.bin .mul 23 59) rfl rfl) (Graph.row wf s u 111 202 (.bin .mul 29 65) rfl rfl) (Graph.row wf s u 112 203 (.bin .add 201 202) rfl rfl) (Graph.row wf s u 113 204 (.bin .add 91 203) rfl rfl) (Graph.row wf s u 114 205 (.bin .mul 24 60) rfl rfl) (Graph.row wf s u 115 206 (.bin .mul 30 66) rfl rfl) (Graph.row wf s u 116 207 (.bin .add 205 206) rfl rfl) (Graph.row wf s u 117 208 (.bin .add 91 207) rfl rfl) (Graph.row wf s u 118 209 (.bin .add 188 204) rfl rfl) (Graph.row wf s u 119 210 (.bin .add 91 196) rfl rfl) (Graph.row wf s u 120 211 (.bin .add 209 210) rfl rfl) (Graph.row wf s u 121 212 (.bin .add 192 208) rfl rfl) (Graph.row wf s u 122 213 (.bin .add 91 200) rfl rfl) (Graph.row wf s u 123 214 (.bin .add 212 213) rfl rfl) (Graph.row wf s u 124 215 (.bin .add 211 214) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 24 ⟨.ge, 19, 309⟩ rfl) (h.get 25 ⟨.le, 19, 310⟩ rfl) (h.get 26 ⟨.ge, 20, 309⟩ rfl) (h.get 27 ⟨.le, 20, 310⟩ rfl) (h.get 28 ⟨.ge, 21, 309⟩ rfl) (h.get 29 ⟨.le, 21, 310⟩ rfl) (h.get 30 ⟨.ge, 22, 309⟩ rfl) (h.get 31 ⟨.le, 22, 310⟩ rfl) (h.get 32 ⟨.ge, 23, 309⟩ rfl) (h.get 33 ⟨.le, 23, 310⟩ rfl) (h.get 34 ⟨.ge, 24, 309⟩ rfl) (h.get 35 ⟨.le, 24, 310⟩ rfl) (h.get 36 ⟨.ge, 25, 309⟩ rfl) (h.get 37 ⟨.le, 25, 310⟩ rfl) (h.get 38 ⟨.ge, 26, 309⟩ rfl) (h.get 39 ⟨.le, 26, 310⟩ rfl) (h.get 40 ⟨.ge, 27, 309⟩ rfl) (h.get 41 ⟨.le, 27, 310⟩ rfl) (h.get 42 ⟨.ge, 28, 309⟩ rfl) (h.get 43 ⟨.le, 28, 310⟩ rfl) (h.get 44 ⟨.ge, 29, 309⟩ rfl) (h.get 45 ⟨.le, 29, 310⟩ rfl) (h.get 46 ⟨.ge, 30, 309⟩ rfl) (h.get 47 ⟨.le, 30, 310⟩ rfl) (h.get 96 ⟨.ge, 55, 309⟩ rfl) (h.get 97 ⟨.le, 55, 310⟩ rfl) (h.get 98 ⟨.ge, 56, 309⟩ rfl) (h.get 99 ⟨.le, 56, 310⟩ rfl) (h.get 100 ⟨.ge, 57, 309⟩ rfl) (h.get 101 ⟨.le, 57, 310⟩ rfl) (h.get 102 ⟨.ge, 58, 309⟩ rfl) (h.get 103 ⟨.le, 58, 310⟩ rfl) (h.get 104 ⟨.ge, 59, 309⟩ rfl) (h.get 105 ⟨.le, 59, 310⟩ rfl) (h.get 106 ⟨.ge, 60, 309⟩ rfl) (h.get 107 ⟨.le, 60, 310⟩ rfl) (h.get 108 ⟨.ge, 61, 309⟩ rfl) (h.get 109 ⟨.le, 61, 310⟩ rfl) (h.get 110 ⟨.ge, 62, 309⟩ rfl) (h.get 111 ⟨.le, 62, 310⟩ rfl) (h.get 112 ⟨.ge, 63, 309⟩ rfl) (h.get 113 ⟨.le, 63, 310⟩ rfl) (h.get 114 ⟨.ge, 64, 309⟩ rfl) (h.get 115 ⟨.le, 64, 310⟩ rfl) (h.get 116 ⟨.ge, 65, 309⟩ rfl) (h.get 117 ⟨.le, 65, 310⟩ rfl) (h.get 118 ⟨.ge, 66, 309⟩ rfl) (h.get 119 ⟨.le, 66, 310⟩ rfl) (by norm_num)

theorem core11 (u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u48 u49 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 x91 x185 x186 x187 x188 x189 x190 x191 x192 x193 x194 x195 x196 x197 x198 x199 x200 x201 x202 x203 x204 x205 x206 x207 x208 x209 x210 x211 x212 x213 x214 x215 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex185 : x185 = (u12 * u48))
    (ex186 : x186 = (u18 * u54))
    (ex187 : x187 = (x185 + x186))
    (ex188 : x188 = (x91 + x187))
    (ex189 : x189 = (u13 * u49))
    (ex190 : x190 = (u19 * u55))
    (ex191 : x191 = (x189 + x190))
    (ex192 : x192 = (x91 + x191))
    (ex193 : x193 = (u14 * u50))
    (ex194 : x194 = (u20 * u56))
    (ex195 : x195 = (x193 + x194))
    (ex196 : x196 = (x91 + x195))
    (ex197 : x197 = (u15 * u51))
    (ex198 : x198 = (u21 * u57))
    (ex199 : x199 = (x197 + x198))
    (ex200 : x200 = (x91 + x199))
    (ex201 : x201 = (u16 * u52))
    (ex202 : x202 = (u22 * u58))
    (ex203 : x203 = (x201 + x202))
    (ex204 : x204 = (x91 + x203))
    (ex205 : x205 = (u17 * u53))
    (ex206 : x206 = (u23 * u59))
    (ex207 : x207 = (x205 + x206))
    (ex208 : x208 = (x91 + x207))
    (ex209 : x209 = (x188 + x204))
    (ex210 : x210 = (x91 + x196))
    (ex211 : x211 = (x209 + x210))
    (ex212 : x212 = (x192 + x208))
    (ex213 : x213 = (x91 + x200))
    (ex214 : x214 = (x212 + x213))
    (ex215 : x215 = (x211 + x214))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x309 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g26 : x309 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g28 : x309 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g29 : u14 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g30 : x309 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g31 : u15 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g32 : x309 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g33 : u16 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g34 : x309 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g35 : u17 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g36 : x309 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g37 : u18 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g38 : x309 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g39 : u19 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g40 : x309 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g41 : u20 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g42 : x309 ≤ u21 + ((0:ℕ):ℝ)/2^0)
    (g43 : u21 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g44 : x309 ≤ u22 + ((0:ℕ):ℝ)/2^0)
    (g45 : u22 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g46 : x309 ≤ u23 + ((0:ℕ):ℝ)/2^0)
    (g47 : u23 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g96 : x309 ≤ u48 + ((0:ℕ):ℝ)/2^0)
    (g97 : u48 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g98 : x309 ≤ u49 + ((0:ℕ):ℝ)/2^0)
    (g99 : u49 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g100 : x309 ≤ u50 + ((0:ℕ):ℝ)/2^0)
    (g101 : u50 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g102 : x309 ≤ u51 + ((0:ℕ):ℝ)/2^0)
    (g103 : u51 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g104 : x309 ≤ u52 + ((0:ℕ):ℝ)/2^0)
    (g105 : u52 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g106 : x309 ≤ u53 + ((0:ℕ):ℝ)/2^0)
    (g107 : u53 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g108 : x309 ≤ u54 + ((0:ℕ):ℝ)/2^0)
    (g109 : u54 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g110 : x309 ≤ u55 + ((0:ℕ):ℝ)/2^0)
    (g111 : u55 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g112 : x309 ≤ u56 + ((0:ℕ):ℝ)/2^0)
    (g113 : u56 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g114 : x309 ≤ u57 + ((0:ℕ):ℝ)/2^0)
    (g115 : u57 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g116 : x309 ≤ u58 + ((0:ℕ):ℝ)/2^0)
    (g117 : u58 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g118 : x309 ≤ u59 + ((0:ℕ):ℝ)/2^0)
    (g119 : u59 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((192:ℤ):ℝ)/((1:ℕ):ℝ))
    : x215 ≤ y0 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u12 := by linear_combination g24 - ex309
  have bd2 : u12 ≤ (4:ℝ) := by linear_combination g25 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u12| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u48 := by linear_combination g96 - ex309
  have bd7 : u48 ≤ (4:ℝ) := by linear_combination g97 + ex310
  have bd8 : |u48| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x185| ≤ (16:ℝ) := by rw [ex185, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u18 := by linear_combination g36 - ex309
  have bd12 : u18 ≤ (4:ℝ) := by linear_combination g37 + ex310
  have bd13 : |u18| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u54 := by linear_combination g108 - ex309
  have bd15 : u54 ≤ (4:ℝ) := by linear_combination g109 + ex310
  have bd16 : |u54| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x186| ≤ (16:ℝ) := by rw [ex186, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x187| ≤ (32:ℝ) := by rw [ex187]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x188| ≤ (32:ℝ) := by rw [ex188]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u16 := by linear_combination g32 - ex309
  have bd23 : u16 ≤ (4:ℝ) := by linear_combination g33 + ex310
  have bd24 : |u16| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u52 := by linear_combination g104 - ex309
  have bd26 : u52 ≤ (4:ℝ) := by linear_combination g105 + ex310
  have bd27 : |u52| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x201| ≤ (16:ℝ) := by rw [ex201, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u22 := by linear_combination g44 - ex309
  have bd30 : u22 ≤ (4:ℝ) := by linear_combination g45 + ex310
  have bd31 : |u22| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u58 := by linear_combination g116 - ex309
  have bd33 : u58 ≤ (4:ℝ) := by linear_combination g117 + ex310
  have bd34 : |u58| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x202| ≤ (16:ℝ) := by rw [ex202, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x203| ≤ (32:ℝ) := by rw [ex203]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x204| ≤ (32:ℝ) := by rw [ex204]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x209| ≤ (64:ℝ) := by rw [ex209]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u14 := by linear_combination g28 - ex309
  have bd41 : u14 ≤ (4:ℝ) := by linear_combination g29 + ex310
  have bd42 : |u14| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u50 := by linear_combination g100 - ex309
  have bd44 : u50 ≤ (4:ℝ) := by linear_combination g101 + ex310
  have bd45 : |u50| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x193| ≤ (16:ℝ) := by rw [ex193, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u20 := by linear_combination g40 - ex309
  have bd48 : u20 ≤ (4:ℝ) := by linear_combination g41 + ex310
  have bd49 : |u20| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u56 := by linear_combination g112 - ex309
  have bd51 : u56 ≤ (4:ℝ) := by linear_combination g113 + ex310
  have bd52 : |u56| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x194| ≤ (16:ℝ) := by rw [ex194, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x195| ≤ (32:ℝ) := by rw [ex195]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x196| ≤ (32:ℝ) := by rw [ex196]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x210| ≤ (32:ℝ) := by rw [ex210]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x211| ≤ (96:ℝ) := by rw [ex211]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u13 := by linear_combination g26 - ex309
  have bd60 : u13 ≤ (4:ℝ) := by linear_combination g27 + ex310
  have bd61 : |u13| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u49 := by linear_combination g98 - ex309
  have bd63 : u49 ≤ (4:ℝ) := by linear_combination g99 + ex310
  have bd64 : |u49| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x189| ≤ (16:ℝ) := by rw [ex189, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u19 := by linear_combination g38 - ex309
  have bd67 : u19 ≤ (4:ℝ) := by linear_combination g39 + ex310
  have bd68 : |u19| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u55 := by linear_combination g110 - ex309
  have bd70 : u55 ≤ (4:ℝ) := by linear_combination g111 + ex310
  have bd71 : |u55| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x190| ≤ (16:ℝ) := by rw [ex190, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x191| ≤ (32:ℝ) := by rw [ex191]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x192| ≤ (32:ℝ) := by rw [ex192]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u17 := by linear_combination g34 - ex309
  have bd76 : u17 ≤ (4:ℝ) := by linear_combination g35 + ex310
  have bd77 : |u17| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u53 := by linear_combination g106 - ex309
  have bd79 : u53 ≤ (4:ℝ) := by linear_combination g107 + ex310
  have bd80 : |u53| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x205| ≤ (16:ℝ) := by rw [ex205, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u23 := by linear_combination g46 - ex309
  have bd83 : u23 ≤ (4:ℝ) := by linear_combination g47 + ex310
  have bd84 : |u23| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u59 := by linear_combination g118 - ex309
  have bd86 : u59 ≤ (4:ℝ) := by linear_combination g119 + ex310
  have bd87 : |u59| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x206| ≤ (16:ℝ) := by rw [ex206, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x207| ≤ (32:ℝ) := by rw [ex207]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x208| ≤ (32:ℝ) := by rw [ex208]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x212| ≤ (64:ℝ) := by rw [ex212]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u15 := by linear_combination g30 - ex309
  have bd93 : u15 ≤ (4:ℝ) := by linear_combination g31 + ex310
  have bd94 : |u15| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u51 := by linear_combination g102 - ex309
  have bd96 : u51 ≤ (4:ℝ) := by linear_combination g103 + ex310
  have bd97 : |u51| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x197| ≤ (16:ℝ) := by rw [ex197, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u21 := by linear_combination g42 - ex309
  have bd100 : u21 ≤ (4:ℝ) := by linear_combination g43 + ex310
  have bd101 : |u21| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u57 := by linear_combination g114 - ex309
  have bd103 : u57 ≤ (4:ℝ) := by linear_combination g115 + ex310
  have bd104 : |u57| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x198| ≤ (16:ℝ) := by rw [ex198, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x199| ≤ (32:ℝ) := by rw [ex199]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x200| ≤ (32:ℝ) := by rw [ex200]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x213| ≤ (32:ℝ) := by rw [ex213]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x214| ≤ (96:ℝ) := by rw [ex214]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x215| ≤ (192:ℝ) := by rw [ex215]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans ((le_abs_self _).trans bd111) (by rw [ey0]; norm_num)

/-- w11 upper bound -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (192:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  exact core11 (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 91) (g.valR s u 185) (g.valR s u 186) (g.valR s u 187) (g.valR s u 188) (g.valR s u 189) (g.valR s u 190) (g.valR s u 191) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 195) (g.valR s u 196) (g.valR s u 197) (g.valR s u 198) (g.valR s u 199) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 203) (g.valR s u 204) (g.valR s u 205) (g.valR s u 206) (g.valR s u 207) (g.valR s u 208) (g.valR s u 209) (g.valR s u 210) (g.valR s u 211) (g.valR s u 212) (g.valR s u 213) (g.valR s u 214) (g.valR s u 215) (g.valR s u 309) (g.valR s u 310) (192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 94 185 (.bin .mul 19 55) rfl rfl) (Graph.row wf s u 95 186 (.bin .mul 25 61) rfl rfl) (Graph.row wf s u 96 187 (.bin .add 185 186) rfl rfl) (Graph.row wf s u 97 188 (.bin .add 91 187) rfl rfl) (Graph.row wf s u 98 189 (.bin .mul 20 56) rfl rfl) (Graph.row wf s u 99 190 (.bin .mul 26 62) rfl rfl) (Graph.row wf s u 100 191 (.bin .add 189 190) rfl rfl) (Graph.row wf s u 101 192 (.bin .add 91 191) rfl rfl) (Graph.row wf s u 102 193 (.bin .mul 21 57) rfl rfl) (Graph.row wf s u 103 194 (.bin .mul 27 63) rfl rfl) (Graph.row wf s u 104 195 (.bin .add 193 194) rfl rfl) (Graph.row wf s u 105 196 (.bin .add 91 195) rfl rfl) (Graph.row wf s u 106 197 (.bin .mul 22 58) rfl rfl) (Graph.row wf s u 107 198 (.bin .mul 28 64) rfl rfl) (Graph.row wf s u 108 199 (.bin .add 197 198) rfl rfl) (Graph.row wf s u 109 200 (.bin .add 91 199) rfl rfl) (Graph.row wf s u 110 201 (.bin .mul 23 59) rfl rfl) (Graph.row wf s u 111 202 (.bin .mul 29 65) rfl rfl) (Graph.row wf s u 112 203 (.bin .add 201 202) rfl rfl) (Graph.row wf s u 113 204 (.bin .add 91 203) rfl rfl) (Graph.row wf s u 114 205 (.bin .mul 24 60) rfl rfl) (Graph.row wf s u 115 206 (.bin .mul 30 66) rfl rfl) (Graph.row wf s u 116 207 (.bin .add 205 206) rfl rfl) (Graph.row wf s u 117 208 (.bin .add 91 207) rfl rfl) (Graph.row wf s u 118 209 (.bin .add 188 204) rfl rfl) (Graph.row wf s u 119 210 (.bin .add 91 196) rfl rfl) (Graph.row wf s u 120 211 (.bin .add 209 210) rfl rfl) (Graph.row wf s u 121 212 (.bin .add 192 208) rfl rfl) (Graph.row wf s u 122 213 (.bin .add 91 200) rfl rfl) (Graph.row wf s u 123 214 (.bin .add 212 213) rfl rfl) (Graph.row wf s u 124 215 (.bin .add 211 214) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 24 ⟨.ge, 19, 309⟩ rfl) (h.get 25 ⟨.le, 19, 310⟩ rfl) (h.get 26 ⟨.ge, 20, 309⟩ rfl) (h.get 27 ⟨.le, 20, 310⟩ rfl) (h.get 28 ⟨.ge, 21, 309⟩ rfl) (h.get 29 ⟨.le, 21, 310⟩ rfl) (h.get 30 ⟨.ge, 22, 309⟩ rfl) (h.get 31 ⟨.le, 22, 310⟩ rfl) (h.get 32 ⟨.ge, 23, 309⟩ rfl) (h.get 33 ⟨.le, 23, 310⟩ rfl) (h.get 34 ⟨.ge, 24, 309⟩ rfl) (h.get 35 ⟨.le, 24, 310⟩ rfl) (h.get 36 ⟨.ge, 25, 309⟩ rfl) (h.get 37 ⟨.le, 25, 310⟩ rfl) (h.get 38 ⟨.ge, 26, 309⟩ rfl) (h.get 39 ⟨.le, 26, 310⟩ rfl) (h.get 40 ⟨.ge, 27, 309⟩ rfl) (h.get 41 ⟨.le, 27, 310⟩ rfl) (h.get 42 ⟨.ge, 28, 309⟩ rfl) (h.get 43 ⟨.le, 28, 310⟩ rfl) (h.get 44 ⟨.ge, 29, 309⟩ rfl) (h.get 45 ⟨.le, 29, 310⟩ rfl) (h.get 46 ⟨.ge, 30, 309⟩ rfl) (h.get 47 ⟨.le, 30, 310⟩ rfl) (h.get 96 ⟨.ge, 55, 309⟩ rfl) (h.get 97 ⟨.le, 55, 310⟩ rfl) (h.get 98 ⟨.ge, 56, 309⟩ rfl) (h.get 99 ⟨.le, 56, 310⟩ rfl) (h.get 100 ⟨.ge, 57, 309⟩ rfl) (h.get 101 ⟨.le, 57, 310⟩ rfl) (h.get 102 ⟨.ge, 58, 309⟩ rfl) (h.get 103 ⟨.le, 58, 310⟩ rfl) (h.get 104 ⟨.ge, 59, 309⟩ rfl) (h.get 105 ⟨.le, 59, 310⟩ rfl) (h.get 106 ⟨.ge, 60, 309⟩ rfl) (h.get 107 ⟨.le, 60, 310⟩ rfl) (h.get 108 ⟨.ge, 61, 309⟩ rfl) (h.get 109 ⟨.le, 61, 310⟩ rfl) (h.get 110 ⟨.ge, 62, 309⟩ rfl) (h.get 111 ⟨.le, 62, 310⟩ rfl) (h.get 112 ⟨.ge, 63, 309⟩ rfl) (h.get 113 ⟨.le, 63, 310⟩ rfl) (h.get 114 ⟨.ge, 64, 309⟩ rfl) (h.get 115 ⟨.le, 64, 310⟩ rfl) (h.get 116 ⟨.ge, 65, 309⟩ rfl) (h.get 117 ⟨.le, 65, 310⟩ rfl) (h.get 118 ⟨.ge, 66, 309⟩ rfl) (h.get 119 ⟨.le, 66, 310⟩ rfl) (by norm_num)

theorem core12 (u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x216 x217 x218 x219 x220 x221 x222 x223 x224 x225 x226 x227 x228 x229 x230 x231 x232 x233 x234 x235 x236 x237 x238 x239 x240 x241 x242 x243 x244 x245 x246 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex216 : x216 = (u12 * u60))
    (ex217 : x217 = (u18 * u66))
    (ex218 : x218 = (x216 + x217))
    (ex219 : x219 = (x91 + x218))
    (ex220 : x220 = (u13 * u61))
    (ex221 : x221 = (u19 * u67))
    (ex222 : x222 = (x220 + x221))
    (ex223 : x223 = (x91 + x222))
    (ex224 : x224 = (u14 * u62))
    (ex225 : x225 = (u20 * u68))
    (ex226 : x226 = (x224 + x225))
    (ex227 : x227 = (x91 + x226))
    (ex228 : x228 = (u15 * u63))
    (ex229 : x229 = (u21 * u69))
    (ex230 : x230 = (x228 + x229))
    (ex231 : x231 = (x91 + x230))
    (ex232 : x232 = (u16 * u64))
    (ex233 : x233 = (u22 * u70))
    (ex234 : x234 = (x232 + x233))
    (ex235 : x235 = (x91 + x234))
    (ex236 : x236 = (u17 * u65))
    (ex237 : x237 = (u23 * u71))
    (ex238 : x238 = (x236 + x237))
    (ex239 : x239 = (x91 + x238))
    (ex240 : x240 = (x219 + x235))
    (ex241 : x241 = (x91 + x227))
    (ex242 : x242 = (x240 + x241))
    (ex243 : x243 = (x223 + x239))
    (ex244 : x244 = (x91 + x231))
    (ex245 : x245 = (x243 + x244))
    (ex246 : x246 = (x242 + x245))
    (ey0 : y0 = (u12 * u60))
    (ey1 : y1 = (u13 * u61))
    (ey2 : y2 = (u14 * u62))
    (ey3 : y3 = (u15 * u63))
    (ey4 : y4 = (u16 * u64))
    (ey5 : y5 = (u17 * u65))
    (ey6 : y6 = (y0 + y1))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (x246 - y10))
    (ey12 : y12 = (u18 * u66))
    (ey13 : y13 = (u19 * u67))
    (ey14 : y14 = (u20 * u68))
    (ey15 : y15 = (u21 * u69))
    (ey16 : y16 = (u22 * u70))
    (ey17 : y17 = (u23 * u71))
    (ey18 : y18 = (y12 + y13))
    (ey19 : y19 = (y14 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (y16 + y20))
    (ey22 : y22 = (y17 + y21))
    : y11 = y22 := by
  have h48 : x218 = u12*u60 + u18*u66 := by linear_combination ex218 + ex216 + ex217
  have h49 : x222 = u13*u61 + u19*u67 := by linear_combination ex222 + ex220 + ex221
  have h50 : x226 = u14*u62 + u20*u68 := by linear_combination ex226 + ex224 + ex225
  have h51 : x230 = u15*u63 + u21*u69 := by linear_combination ex230 + ex228 + ex229
  have h52 : x234 = u16*u64 + u22*u70 := by linear_combination ex234 + ex232 + ex233
  have h53 : x238 = u17*u65 + u23*u71 := by linear_combination ex238 + ex236 + ex237
  have h54 : x219 = u12*u60 + u18*u66 := by linear_combination ex219 + ex91 + h48
  have h55 : x235 = u16*u64 + u22*u70 := by linear_combination ex235 + ex91 + h52
  have h56 : x240 = u12*u60 + u16*u64 + u18*u66 + u22*u70 := by linear_combination ex240 + h54 + h55
  have h57 : x227 = u14*u62 + u20*u68 := by linear_combination ex227 + ex91 + h50
  have h58 : x241 = u14*u62 + u20*u68 := by linear_combination ex241 + ex91 + h57
  have h59 : x242 = u12*u60 + u14*u62 + u16*u64 + u18*u66 + u20*u68 + u22*u70 := by linear_combination ex242 + h56 + h58
  have h60 : x223 = u13*u61 + u19*u67 := by linear_combination ex223 + ex91 + h49
  have h61 : x239 = u17*u65 + u23*u71 := by linear_combination ex239 + ex91 + h53
  have h62 : x243 = u13*u61 + u17*u65 + u19*u67 + u23*u71 := by linear_combination ex243 + h60 + h61
  have h63 : x231 = u15*u63 + u21*u69 := by linear_combination ex231 + ex91 + h51
  have h64 : x244 = u15*u63 + u21*u69 := by linear_combination ex244 + ex91 + h63
  have h65 : x245 = u13*u61 + u15*u63 + u17*u65 + u19*u67 + u21*u69 + u23*u71 := by linear_combination ex245 + h62 + h64
  have h66 : x246 = u12*u60 + u13*u61 + u14*u62 + u15*u63 + u16*u64 + u17*u65 + u18*u66 + u19*u67 + u20*u68 + u21*u69 + u22*u70 + u23*u71 := by linear_combination ex246 + h59 + h65
  have h67 : y6 = u12*u60 + u13*u61 := by linear_combination ey6 + ey0 + ey1
  have h68 : y7 = u12*u60 + u13*u61 + u14*u62 := by linear_combination ey7 + ey2 + h67
  have h69 : y8 = u12*u60 + u13*u61 + u14*u62 + u15*u63 := by linear_combination ey8 + ey3 + h68
  have h70 : y9 = u12*u60 + u13*u61 + u14*u62 + u15*u63 + u16*u64 := by linear_combination ey9 + ey4 + h69
  have h71 : y10 = u12*u60 + u13*u61 + u14*u62 + u15*u63 + u16*u64 + u17*u65 := by linear_combination ey10 + ey5 + h70
  have h72 : y18 = u18*u66 + u19*u67 := by linear_combination ey18 + ey12 + ey13
  have h73 : y19 = u18*u66 + u19*u67 + u20*u68 := by linear_combination ey19 + ey14 + h72
  have h74 : y20 = u18*u66 + u19*u67 + u20*u68 + u21*u69 := by linear_combination ey20 + ey15 + h73
  have h75 : y21 = u18*u66 + u19*u67 + u20*u68 + u21*u69 + u22*u70 := by linear_combination ey21 + ey16 + h74
  have h76 : y11 = u18*u66 + u19*u67 + u20*u68 + u21*u69 + u22*u70 + u23*u71 := by linear_combination ey11 + h66 - h71
  have h77 : y22 = u18*u66 + u19*u67 + u20*u68 + u21*u69 + u22*u70 + u23*u71 := by linear_combination ey22 + ey17 + h75
  have h78 : y11 = y22 := by linear_combination h76 - h77
  exact h78

/-- w12 side balance -/
def Fact12 (s u n : Nat → ℝ) : Prop := ((n 4) - (((u 17) * (u 65)) + (((u 16) * (u 64)) + (((u 15) * (u 63)) + (((u 14) * (u 62)) + (((u 12) * (u 60)) + ((u 13) * (u 61)))))))) = (((u 23) * (u 71)) + (((u 22) * (u 70)) + (((u 21) * (u 69)) + (((u 20) * (u 68)) + (((u 18) * (u 66)) + ((u 19) * (u 67)))))))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 17 24 rfl rfl), ← (Graph.input wf s u 65 72 rfl rfl), ← (Graph.input wf s u 16 23 rfl rfl), ← (Graph.input wf s u 64 71 rfl rfl), ← (Graph.input wf s u 15 22 rfl rfl), ← (Graph.input wf s u 63 70 rfl rfl), ← (Graph.input wf s u 14 21 rfl rfl), ← (Graph.input wf s u 62 69 rfl rfl), ← (Graph.input wf s u 12 19 rfl rfl), ← (Graph.input wf s u 60 67 rfl rfl), ← (Graph.input wf s u 13 20 rfl rfl), ← (Graph.input wf s u 61 68 rfl rfl), ← (Graph.input wf s u 23 30 rfl rfl), ← (Graph.input wf s u 71 78 rfl rfl), ← (Graph.input wf s u 22 29 rfl rfl), ← (Graph.input wf s u 70 77 rfl rfl), ← (Graph.input wf s u 21 28 rfl rfl), ← (Graph.input wf s u 69 76 rfl rfl), ← (Graph.input wf s u 20 27 rfl rfl), ← (Graph.input wf s u 68 75 rfl rfl), ← (Graph.input wf s u 18 25 rfl rfl), ← (Graph.input wf s u 66 73 rfl rfl), ← (Graph.input wf s u 19 26 rfl rfl), ← (Graph.input wf s u 67 74 rfl rfl)]
  exact core12 (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 216) (g.valR s u 217) (g.valR s u 218) (g.valR s u 219) (g.valR s u 220) (g.valR s u 221) (g.valR s u 222) (g.valR s u 223) (g.valR s u 224) (g.valR s u 225) (g.valR s u 226) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 230) (g.valR s u 231) (g.valR s u 232) (g.valR s u 233) (g.valR s u 234) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 238) (g.valR s u 239) (g.valR s u 240) (g.valR s u 241) (g.valR s u 242) (g.valR s u 243) (g.valR s u 244) (g.valR s u 245) (g.valR s u 246) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 125 216 (.bin .mul 19 67) rfl rfl) (Graph.row wf s u 126 217 (.bin .mul 25 73) rfl rfl) (Graph.row wf s u 127 218 (.bin .add 216 217) rfl rfl) (Graph.row wf s u 128 219 (.bin .add 91 218) rfl rfl) (Graph.row wf s u 129 220 (.bin .mul 20 68) rfl rfl) (Graph.row wf s u 130 221 (.bin .mul 26 74) rfl rfl) (Graph.row wf s u 131 222 (.bin .add 220 221) rfl rfl) (Graph.row wf s u 132 223 (.bin .add 91 222) rfl rfl) (Graph.row wf s u 133 224 (.bin .mul 21 69) rfl rfl) (Graph.row wf s u 134 225 (.bin .mul 27 75) rfl rfl) (Graph.row wf s u 135 226 (.bin .add 224 225) rfl rfl) (Graph.row wf s u 136 227 (.bin .add 91 226) rfl rfl) (Graph.row wf s u 137 228 (.bin .mul 22 70) rfl rfl) (Graph.row wf s u 138 229 (.bin .mul 28 76) rfl rfl) (Graph.row wf s u 139 230 (.bin .add 228 229) rfl rfl) (Graph.row wf s u 140 231 (.bin .add 91 230) rfl rfl) (Graph.row wf s u 141 232 (.bin .mul 23 71) rfl rfl) (Graph.row wf s u 142 233 (.bin .mul 29 77) rfl rfl) (Graph.row wf s u 143 234 (.bin .add 232 233) rfl rfl) (Graph.row wf s u 144 235 (.bin .add 91 234) rfl rfl) (Graph.row wf s u 145 236 (.bin .mul 24 72) rfl rfl) (Graph.row wf s u 146 237 (.bin .mul 30 78) rfl rfl) (Graph.row wf s u 147 238 (.bin .add 236 237) rfl rfl) (Graph.row wf s u 148 239 (.bin .add 91 238) rfl rfl) (Graph.row wf s u 149 240 (.bin .add 219 235) rfl rfl) (Graph.row wf s u 150 241 (.bin .add 91 227) rfl rfl) (Graph.row wf s u 151 242 (.bin .add 240 241) rfl rfl) (Graph.row wf s u 152 243 (.bin .add 223 239) rfl rfl) (Graph.row wf s u 153 244 (.bin .add 91 231) rfl rfl) (Graph.row wf s u 154 245 (.bin .add 243 244) rfl rfl) (Graph.row wf s u 155 246 (.bin .add 242 245) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core13 (u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x216 x217 x218 x219 x220 x221 x222 x223 x224 x225 x226 x227 x228 x229 x230 x231 x232 x233 x234 x235 x236 x237 x238 x239 x240 x241 x242 x243 x244 x245 x246 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex216 : x216 = (u12 * u60))
    (ex217 : x217 = (u18 * u66))
    (ex218 : x218 = (x216 + x217))
    (ex219 : x219 = (x91 + x218))
    (ex220 : x220 = (u13 * u61))
    (ex221 : x221 = (u19 * u67))
    (ex222 : x222 = (x220 + x221))
    (ex223 : x223 = (x91 + x222))
    (ex224 : x224 = (u14 * u62))
    (ex225 : x225 = (u20 * u68))
    (ex226 : x226 = (x224 + x225))
    (ex227 : x227 = (x91 + x226))
    (ex228 : x228 = (u15 * u63))
    (ex229 : x229 = (u21 * u69))
    (ex230 : x230 = (x228 + x229))
    (ex231 : x231 = (x91 + x230))
    (ex232 : x232 = (u16 * u64))
    (ex233 : x233 = (u22 * u70))
    (ex234 : x234 = (x232 + x233))
    (ex235 : x235 = (x91 + x234))
    (ex236 : x236 = (u17 * u65))
    (ex237 : x237 = (u23 * u71))
    (ex238 : x238 = (x236 + x237))
    (ex239 : x239 = (x91 + x238))
    (ex240 : x240 = (x219 + x235))
    (ex241 : x241 = (x91 + x227))
    (ex242 : x242 = (x240 + x241))
    (ex243 : x243 = (x223 + x239))
    (ex244 : x244 = (x91 + x231))
    (ex245 : x245 = (x243 + x244))
    (ex246 : x246 = (x242 + x245))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x309 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g26 : x309 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g28 : x309 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g29 : u14 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g30 : x309 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g31 : u15 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g32 : x309 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g33 : u16 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g34 : x309 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g35 : u17 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g36 : x309 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g37 : u18 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g38 : x309 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g39 : u19 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g40 : x309 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g41 : u20 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g42 : x309 ≤ u21 + ((0:ℕ):ℝ)/2^0)
    (g43 : u21 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g44 : x309 ≤ u22 + ((0:ℕ):ℝ)/2^0)
    (g45 : u22 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g46 : x309 ≤ u23 + ((0:ℕ):ℝ)/2^0)
    (g47 : u23 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g120 : x309 ≤ u60 + ((0:ℕ):ℝ)/2^0)
    (g121 : u60 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g122 : x309 ≤ u61 + ((0:ℕ):ℝ)/2^0)
    (g123 : u61 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g124 : x309 ≤ u62 + ((0:ℕ):ℝ)/2^0)
    (g125 : u62 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g126 : x309 ≤ u63 + ((0:ℕ):ℝ)/2^0)
    (g127 : u63 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g128 : x309 ≤ u64 + ((0:ℕ):ℝ)/2^0)
    (g129 : u64 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g130 : x309 ≤ u65 + ((0:ℕ):ℝ)/2^0)
    (g131 : u65 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g132 : x309 ≤ u66 + ((0:ℕ):ℝ)/2^0)
    (g133 : u66 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g134 : x309 ≤ u67 + ((0:ℕ):ℝ)/2^0)
    (g135 : u67 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g136 : x309 ≤ u68 + ((0:ℕ):ℝ)/2^0)
    (g137 : u68 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g138 : x309 ≤ u69 + ((0:ℕ):ℝ)/2^0)
    (g139 : u69 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g140 : x309 ≤ u70 + ((0:ℕ):ℝ)/2^0)
    (g141 : u70 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g142 : x309 ≤ u71 + ((0:ℕ):ℝ)/2^0)
    (g143 : u71 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-192:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x246 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u12 := by linear_combination g24 - ex309
  have bd2 : u12 ≤ (4:ℝ) := by linear_combination g25 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u12| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u60 := by linear_combination g120 - ex309
  have bd7 : u60 ≤ (4:ℝ) := by linear_combination g121 + ex310
  have bd8 : |u60| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x216| ≤ (16:ℝ) := by rw [ex216, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u18 := by linear_combination g36 - ex309
  have bd12 : u18 ≤ (4:ℝ) := by linear_combination g37 + ex310
  have bd13 : |u18| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u66 := by linear_combination g132 - ex309
  have bd15 : u66 ≤ (4:ℝ) := by linear_combination g133 + ex310
  have bd16 : |u66| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x217| ≤ (16:ℝ) := by rw [ex217, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x218| ≤ (32:ℝ) := by rw [ex218]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x219| ≤ (32:ℝ) := by rw [ex219]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u16 := by linear_combination g32 - ex309
  have bd23 : u16 ≤ (4:ℝ) := by linear_combination g33 + ex310
  have bd24 : |u16| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u64 := by linear_combination g128 - ex309
  have bd26 : u64 ≤ (4:ℝ) := by linear_combination g129 + ex310
  have bd27 : |u64| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x232| ≤ (16:ℝ) := by rw [ex232, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u22 := by linear_combination g44 - ex309
  have bd30 : u22 ≤ (4:ℝ) := by linear_combination g45 + ex310
  have bd31 : |u22| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u70 := by linear_combination g140 - ex309
  have bd33 : u70 ≤ (4:ℝ) := by linear_combination g141 + ex310
  have bd34 : |u70| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x233| ≤ (16:ℝ) := by rw [ex233, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x234| ≤ (32:ℝ) := by rw [ex234]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x235| ≤ (32:ℝ) := by rw [ex235]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x240| ≤ (64:ℝ) := by rw [ex240]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u14 := by linear_combination g28 - ex309
  have bd41 : u14 ≤ (4:ℝ) := by linear_combination g29 + ex310
  have bd42 : |u14| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u62 := by linear_combination g124 - ex309
  have bd44 : u62 ≤ (4:ℝ) := by linear_combination g125 + ex310
  have bd45 : |u62| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x224| ≤ (16:ℝ) := by rw [ex224, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u20 := by linear_combination g40 - ex309
  have bd48 : u20 ≤ (4:ℝ) := by linear_combination g41 + ex310
  have bd49 : |u20| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u68 := by linear_combination g136 - ex309
  have bd51 : u68 ≤ (4:ℝ) := by linear_combination g137 + ex310
  have bd52 : |u68| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x225| ≤ (16:ℝ) := by rw [ex225, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x226| ≤ (32:ℝ) := by rw [ex226]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x227| ≤ (32:ℝ) := by rw [ex227]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x241| ≤ (32:ℝ) := by rw [ex241]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x242| ≤ (96:ℝ) := by rw [ex242]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u13 := by linear_combination g26 - ex309
  have bd60 : u13 ≤ (4:ℝ) := by linear_combination g27 + ex310
  have bd61 : |u13| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u61 := by linear_combination g122 - ex309
  have bd63 : u61 ≤ (4:ℝ) := by linear_combination g123 + ex310
  have bd64 : |u61| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x220| ≤ (16:ℝ) := by rw [ex220, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u19 := by linear_combination g38 - ex309
  have bd67 : u19 ≤ (4:ℝ) := by linear_combination g39 + ex310
  have bd68 : |u19| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u67 := by linear_combination g134 - ex309
  have bd70 : u67 ≤ (4:ℝ) := by linear_combination g135 + ex310
  have bd71 : |u67| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x221| ≤ (16:ℝ) := by rw [ex221, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x222| ≤ (32:ℝ) := by rw [ex222]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x223| ≤ (32:ℝ) := by rw [ex223]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u17 := by linear_combination g34 - ex309
  have bd76 : u17 ≤ (4:ℝ) := by linear_combination g35 + ex310
  have bd77 : |u17| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u65 := by linear_combination g130 - ex309
  have bd79 : u65 ≤ (4:ℝ) := by linear_combination g131 + ex310
  have bd80 : |u65| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x236| ≤ (16:ℝ) := by rw [ex236, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u23 := by linear_combination g46 - ex309
  have bd83 : u23 ≤ (4:ℝ) := by linear_combination g47 + ex310
  have bd84 : |u23| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u71 := by linear_combination g142 - ex309
  have bd86 : u71 ≤ (4:ℝ) := by linear_combination g143 + ex310
  have bd87 : |u71| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x237| ≤ (16:ℝ) := by rw [ex237, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x238| ≤ (32:ℝ) := by rw [ex238]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x239| ≤ (32:ℝ) := by rw [ex239]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x243| ≤ (64:ℝ) := by rw [ex243]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u15 := by linear_combination g30 - ex309
  have bd93 : u15 ≤ (4:ℝ) := by linear_combination g31 + ex310
  have bd94 : |u15| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u63 := by linear_combination g126 - ex309
  have bd96 : u63 ≤ (4:ℝ) := by linear_combination g127 + ex310
  have bd97 : |u63| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x228| ≤ (16:ℝ) := by rw [ex228, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u21 := by linear_combination g42 - ex309
  have bd100 : u21 ≤ (4:ℝ) := by linear_combination g43 + ex310
  have bd101 : |u21| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u69 := by linear_combination g138 - ex309
  have bd103 : u69 ≤ (4:ℝ) := by linear_combination g139 + ex310
  have bd104 : |u69| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x229| ≤ (16:ℝ) := by rw [ex229, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x230| ≤ (32:ℝ) := by rw [ex230]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x231| ≤ (32:ℝ) := by rw [ex231]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x244| ≤ (32:ℝ) := by rw [ex244]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x245| ≤ (96:ℝ) := by rw [ex245]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x246| ≤ (192:ℝ) := by rw [ex246]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans (by rw [ey0]; norm_num) (abs_le.mp bd111).1

/-- w12 lower bound -/
def Fact13 (s u n : Nat → ℝ) : Prop := (-192:ℝ) ≤ (n 4)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  exact core13 (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 216) (g.valR s u 217) (g.valR s u 218) (g.valR s u 219) (g.valR s u 220) (g.valR s u 221) (g.valR s u 222) (g.valR s u 223) (g.valR s u 224) (g.valR s u 225) (g.valR s u 226) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 230) (g.valR s u 231) (g.valR s u 232) (g.valR s u 233) (g.valR s u 234) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 238) (g.valR s u 239) (g.valR s u 240) (g.valR s u 241) (g.valR s u 242) (g.valR s u 243) (g.valR s u 244) (g.valR s u 245) (g.valR s u 246) (g.valR s u 309) (g.valR s u 310) (-192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 125 216 (.bin .mul 19 67) rfl rfl) (Graph.row wf s u 126 217 (.bin .mul 25 73) rfl rfl) (Graph.row wf s u 127 218 (.bin .add 216 217) rfl rfl) (Graph.row wf s u 128 219 (.bin .add 91 218) rfl rfl) (Graph.row wf s u 129 220 (.bin .mul 20 68) rfl rfl) (Graph.row wf s u 130 221 (.bin .mul 26 74) rfl rfl) (Graph.row wf s u 131 222 (.bin .add 220 221) rfl rfl) (Graph.row wf s u 132 223 (.bin .add 91 222) rfl rfl) (Graph.row wf s u 133 224 (.bin .mul 21 69) rfl rfl) (Graph.row wf s u 134 225 (.bin .mul 27 75) rfl rfl) (Graph.row wf s u 135 226 (.bin .add 224 225) rfl rfl) (Graph.row wf s u 136 227 (.bin .add 91 226) rfl rfl) (Graph.row wf s u 137 228 (.bin .mul 22 70) rfl rfl) (Graph.row wf s u 138 229 (.bin .mul 28 76) rfl rfl) (Graph.row wf s u 139 230 (.bin .add 228 229) rfl rfl) (Graph.row wf s u 140 231 (.bin .add 91 230) rfl rfl) (Graph.row wf s u 141 232 (.bin .mul 23 71) rfl rfl) (Graph.row wf s u 142 233 (.bin .mul 29 77) rfl rfl) (Graph.row wf s u 143 234 (.bin .add 232 233) rfl rfl) (Graph.row wf s u 144 235 (.bin .add 91 234) rfl rfl) (Graph.row wf s u 145 236 (.bin .mul 24 72) rfl rfl) (Graph.row wf s u 146 237 (.bin .mul 30 78) rfl rfl) (Graph.row wf s u 147 238 (.bin .add 236 237) rfl rfl) (Graph.row wf s u 148 239 (.bin .add 91 238) rfl rfl) (Graph.row wf s u 149 240 (.bin .add 219 235) rfl rfl) (Graph.row wf s u 150 241 (.bin .add 91 227) rfl rfl) (Graph.row wf s u 151 242 (.bin .add 240 241) rfl rfl) (Graph.row wf s u 152 243 (.bin .add 223 239) rfl rfl) (Graph.row wf s u 153 244 (.bin .add 91 231) rfl rfl) (Graph.row wf s u 154 245 (.bin .add 243 244) rfl rfl) (Graph.row wf s u 155 246 (.bin .add 242 245) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 24 ⟨.ge, 19, 309⟩ rfl) (h.get 25 ⟨.le, 19, 310⟩ rfl) (h.get 26 ⟨.ge, 20, 309⟩ rfl) (h.get 27 ⟨.le, 20, 310⟩ rfl) (h.get 28 ⟨.ge, 21, 309⟩ rfl) (h.get 29 ⟨.le, 21, 310⟩ rfl) (h.get 30 ⟨.ge, 22, 309⟩ rfl) (h.get 31 ⟨.le, 22, 310⟩ rfl) (h.get 32 ⟨.ge, 23, 309⟩ rfl) (h.get 33 ⟨.le, 23, 310⟩ rfl) (h.get 34 ⟨.ge, 24, 309⟩ rfl) (h.get 35 ⟨.le, 24, 310⟩ rfl) (h.get 36 ⟨.ge, 25, 309⟩ rfl) (h.get 37 ⟨.le, 25, 310⟩ rfl) (h.get 38 ⟨.ge, 26, 309⟩ rfl) (h.get 39 ⟨.le, 26, 310⟩ rfl) (h.get 40 ⟨.ge, 27, 309⟩ rfl) (h.get 41 ⟨.le, 27, 310⟩ rfl) (h.get 42 ⟨.ge, 28, 309⟩ rfl) (h.get 43 ⟨.le, 28, 310⟩ rfl) (h.get 44 ⟨.ge, 29, 309⟩ rfl) (h.get 45 ⟨.le, 29, 310⟩ rfl) (h.get 46 ⟨.ge, 30, 309⟩ rfl) (h.get 47 ⟨.le, 30, 310⟩ rfl) (h.get 120 ⟨.ge, 67, 309⟩ rfl) (h.get 121 ⟨.le, 67, 310⟩ rfl) (h.get 122 ⟨.ge, 68, 309⟩ rfl) (h.get 123 ⟨.le, 68, 310⟩ rfl) (h.get 124 ⟨.ge, 69, 309⟩ rfl) (h.get 125 ⟨.le, 69, 310⟩ rfl) (h.get 126 ⟨.ge, 70, 309⟩ rfl) (h.get 127 ⟨.le, 70, 310⟩ rfl) (h.get 128 ⟨.ge, 71, 309⟩ rfl) (h.get 129 ⟨.le, 71, 310⟩ rfl) (h.get 130 ⟨.ge, 72, 309⟩ rfl) (h.get 131 ⟨.le, 72, 310⟩ rfl) (h.get 132 ⟨.ge, 73, 309⟩ rfl) (h.get 133 ⟨.le, 73, 310⟩ rfl) (h.get 134 ⟨.ge, 74, 309⟩ rfl) (h.get 135 ⟨.le, 74, 310⟩ rfl) (h.get 136 ⟨.ge, 75, 309⟩ rfl) (h.get 137 ⟨.le, 75, 310⟩ rfl) (h.get 138 ⟨.ge, 76, 309⟩ rfl) (h.get 139 ⟨.le, 76, 310⟩ rfl) (h.get 140 ⟨.ge, 77, 309⟩ rfl) (h.get 141 ⟨.le, 77, 310⟩ rfl) (h.get 142 ⟨.ge, 78, 309⟩ rfl) (h.get 143 ⟨.le, 78, 310⟩ rfl) (by norm_num)

theorem core14 (u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x216 x217 x218 x219 x220 x221 x222 x223 x224 x225 x226 x227 x228 x229 x230 x231 x232 x233 x234 x235 x236 x237 x238 x239 x240 x241 x242 x243 x244 x245 x246 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex216 : x216 = (u12 * u60))
    (ex217 : x217 = (u18 * u66))
    (ex218 : x218 = (x216 + x217))
    (ex219 : x219 = (x91 + x218))
    (ex220 : x220 = (u13 * u61))
    (ex221 : x221 = (u19 * u67))
    (ex222 : x222 = (x220 + x221))
    (ex223 : x223 = (x91 + x222))
    (ex224 : x224 = (u14 * u62))
    (ex225 : x225 = (u20 * u68))
    (ex226 : x226 = (x224 + x225))
    (ex227 : x227 = (x91 + x226))
    (ex228 : x228 = (u15 * u63))
    (ex229 : x229 = (u21 * u69))
    (ex230 : x230 = (x228 + x229))
    (ex231 : x231 = (x91 + x230))
    (ex232 : x232 = (u16 * u64))
    (ex233 : x233 = (u22 * u70))
    (ex234 : x234 = (x232 + x233))
    (ex235 : x235 = (x91 + x234))
    (ex236 : x236 = (u17 * u65))
    (ex237 : x237 = (u23 * u71))
    (ex238 : x238 = (x236 + x237))
    (ex239 : x239 = (x91 + x238))
    (ex240 : x240 = (x219 + x235))
    (ex241 : x241 = (x91 + x227))
    (ex242 : x242 = (x240 + x241))
    (ex243 : x243 = (x223 + x239))
    (ex244 : x244 = (x91 + x231))
    (ex245 : x245 = (x243 + x244))
    (ex246 : x246 = (x242 + x245))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x309 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g26 : x309 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g28 : x309 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g29 : u14 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g30 : x309 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g31 : u15 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g32 : x309 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g33 : u16 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g34 : x309 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g35 : u17 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g36 : x309 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g37 : u18 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g38 : x309 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g39 : u19 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g40 : x309 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g41 : u20 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g42 : x309 ≤ u21 + ((0:ℕ):ℝ)/2^0)
    (g43 : u21 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g44 : x309 ≤ u22 + ((0:ℕ):ℝ)/2^0)
    (g45 : u22 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g46 : x309 ≤ u23 + ((0:ℕ):ℝ)/2^0)
    (g47 : u23 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g120 : x309 ≤ u60 + ((0:ℕ):ℝ)/2^0)
    (g121 : u60 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g122 : x309 ≤ u61 + ((0:ℕ):ℝ)/2^0)
    (g123 : u61 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g124 : x309 ≤ u62 + ((0:ℕ):ℝ)/2^0)
    (g125 : u62 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g126 : x309 ≤ u63 + ((0:ℕ):ℝ)/2^0)
    (g127 : u63 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g128 : x309 ≤ u64 + ((0:ℕ):ℝ)/2^0)
    (g129 : u64 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g130 : x309 ≤ u65 + ((0:ℕ):ℝ)/2^0)
    (g131 : u65 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g132 : x309 ≤ u66 + ((0:ℕ):ℝ)/2^0)
    (g133 : u66 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g134 : x309 ≤ u67 + ((0:ℕ):ℝ)/2^0)
    (g135 : u67 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g136 : x309 ≤ u68 + ((0:ℕ):ℝ)/2^0)
    (g137 : u68 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g138 : x309 ≤ u69 + ((0:ℕ):ℝ)/2^0)
    (g139 : u69 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g140 : x309 ≤ u70 + ((0:ℕ):ℝ)/2^0)
    (g141 : u70 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g142 : x309 ≤ u71 + ((0:ℕ):ℝ)/2^0)
    (g143 : u71 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((192:ℤ):ℝ)/((1:ℕ):ℝ))
    : x246 ≤ y0 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u12 := by linear_combination g24 - ex309
  have bd2 : u12 ≤ (4:ℝ) := by linear_combination g25 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u12| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u60 := by linear_combination g120 - ex309
  have bd7 : u60 ≤ (4:ℝ) := by linear_combination g121 + ex310
  have bd8 : |u60| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x216| ≤ (16:ℝ) := by rw [ex216, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u18 := by linear_combination g36 - ex309
  have bd12 : u18 ≤ (4:ℝ) := by linear_combination g37 + ex310
  have bd13 : |u18| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u66 := by linear_combination g132 - ex309
  have bd15 : u66 ≤ (4:ℝ) := by linear_combination g133 + ex310
  have bd16 : |u66| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x217| ≤ (16:ℝ) := by rw [ex217, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x218| ≤ (32:ℝ) := by rw [ex218]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x219| ≤ (32:ℝ) := by rw [ex219]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u16 := by linear_combination g32 - ex309
  have bd23 : u16 ≤ (4:ℝ) := by linear_combination g33 + ex310
  have bd24 : |u16| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u64 := by linear_combination g128 - ex309
  have bd26 : u64 ≤ (4:ℝ) := by linear_combination g129 + ex310
  have bd27 : |u64| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x232| ≤ (16:ℝ) := by rw [ex232, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u22 := by linear_combination g44 - ex309
  have bd30 : u22 ≤ (4:ℝ) := by linear_combination g45 + ex310
  have bd31 : |u22| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u70 := by linear_combination g140 - ex309
  have bd33 : u70 ≤ (4:ℝ) := by linear_combination g141 + ex310
  have bd34 : |u70| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x233| ≤ (16:ℝ) := by rw [ex233, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x234| ≤ (32:ℝ) := by rw [ex234]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x235| ≤ (32:ℝ) := by rw [ex235]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x240| ≤ (64:ℝ) := by rw [ex240]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u14 := by linear_combination g28 - ex309
  have bd41 : u14 ≤ (4:ℝ) := by linear_combination g29 + ex310
  have bd42 : |u14| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u62 := by linear_combination g124 - ex309
  have bd44 : u62 ≤ (4:ℝ) := by linear_combination g125 + ex310
  have bd45 : |u62| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x224| ≤ (16:ℝ) := by rw [ex224, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u20 := by linear_combination g40 - ex309
  have bd48 : u20 ≤ (4:ℝ) := by linear_combination g41 + ex310
  have bd49 : |u20| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u68 := by linear_combination g136 - ex309
  have bd51 : u68 ≤ (4:ℝ) := by linear_combination g137 + ex310
  have bd52 : |u68| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x225| ≤ (16:ℝ) := by rw [ex225, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x226| ≤ (32:ℝ) := by rw [ex226]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x227| ≤ (32:ℝ) := by rw [ex227]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x241| ≤ (32:ℝ) := by rw [ex241]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x242| ≤ (96:ℝ) := by rw [ex242]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u13 := by linear_combination g26 - ex309
  have bd60 : u13 ≤ (4:ℝ) := by linear_combination g27 + ex310
  have bd61 : |u13| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u61 := by linear_combination g122 - ex309
  have bd63 : u61 ≤ (4:ℝ) := by linear_combination g123 + ex310
  have bd64 : |u61| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x220| ≤ (16:ℝ) := by rw [ex220, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u19 := by linear_combination g38 - ex309
  have bd67 : u19 ≤ (4:ℝ) := by linear_combination g39 + ex310
  have bd68 : |u19| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u67 := by linear_combination g134 - ex309
  have bd70 : u67 ≤ (4:ℝ) := by linear_combination g135 + ex310
  have bd71 : |u67| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x221| ≤ (16:ℝ) := by rw [ex221, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x222| ≤ (32:ℝ) := by rw [ex222]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x223| ≤ (32:ℝ) := by rw [ex223]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u17 := by linear_combination g34 - ex309
  have bd76 : u17 ≤ (4:ℝ) := by linear_combination g35 + ex310
  have bd77 : |u17| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u65 := by linear_combination g130 - ex309
  have bd79 : u65 ≤ (4:ℝ) := by linear_combination g131 + ex310
  have bd80 : |u65| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x236| ≤ (16:ℝ) := by rw [ex236, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u23 := by linear_combination g46 - ex309
  have bd83 : u23 ≤ (4:ℝ) := by linear_combination g47 + ex310
  have bd84 : |u23| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u71 := by linear_combination g142 - ex309
  have bd86 : u71 ≤ (4:ℝ) := by linear_combination g143 + ex310
  have bd87 : |u71| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x237| ≤ (16:ℝ) := by rw [ex237, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x238| ≤ (32:ℝ) := by rw [ex238]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x239| ≤ (32:ℝ) := by rw [ex239]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x243| ≤ (64:ℝ) := by rw [ex243]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u15 := by linear_combination g30 - ex309
  have bd93 : u15 ≤ (4:ℝ) := by linear_combination g31 + ex310
  have bd94 : |u15| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u63 := by linear_combination g126 - ex309
  have bd96 : u63 ≤ (4:ℝ) := by linear_combination g127 + ex310
  have bd97 : |u63| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x228| ≤ (16:ℝ) := by rw [ex228, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u21 := by linear_combination g42 - ex309
  have bd100 : u21 ≤ (4:ℝ) := by linear_combination g43 + ex310
  have bd101 : |u21| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u69 := by linear_combination g138 - ex309
  have bd103 : u69 ≤ (4:ℝ) := by linear_combination g139 + ex310
  have bd104 : |u69| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x229| ≤ (16:ℝ) := by rw [ex229, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x230| ≤ (32:ℝ) := by rw [ex230]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x231| ≤ (32:ℝ) := by rw [ex231]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x244| ≤ (32:ℝ) := by rw [ex244]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x245| ≤ (96:ℝ) := by rw [ex245]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x246| ≤ (192:ℝ) := by rw [ex246]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans ((le_abs_self _).trans bd111) (by rw [ey0]; norm_num)

/-- w12 upper bound -/
def Fact14 (s u n : Nat → ℝ) : Prop := (n 4) ≤ (192:ℝ)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  exact core14 (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 216) (g.valR s u 217) (g.valR s u 218) (g.valR s u 219) (g.valR s u 220) (g.valR s u 221) (g.valR s u 222) (g.valR s u 223) (g.valR s u 224) (g.valR s u 225) (g.valR s u 226) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 230) (g.valR s u 231) (g.valR s u 232) (g.valR s u 233) (g.valR s u 234) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 238) (g.valR s u 239) (g.valR s u 240) (g.valR s u 241) (g.valR s u 242) (g.valR s u 243) (g.valR s u 244) (g.valR s u 245) (g.valR s u 246) (g.valR s u 309) (g.valR s u 310) (192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 125 216 (.bin .mul 19 67) rfl rfl) (Graph.row wf s u 126 217 (.bin .mul 25 73) rfl rfl) (Graph.row wf s u 127 218 (.bin .add 216 217) rfl rfl) (Graph.row wf s u 128 219 (.bin .add 91 218) rfl rfl) (Graph.row wf s u 129 220 (.bin .mul 20 68) rfl rfl) (Graph.row wf s u 130 221 (.bin .mul 26 74) rfl rfl) (Graph.row wf s u 131 222 (.bin .add 220 221) rfl rfl) (Graph.row wf s u 132 223 (.bin .add 91 222) rfl rfl) (Graph.row wf s u 133 224 (.bin .mul 21 69) rfl rfl) (Graph.row wf s u 134 225 (.bin .mul 27 75) rfl rfl) (Graph.row wf s u 135 226 (.bin .add 224 225) rfl rfl) (Graph.row wf s u 136 227 (.bin .add 91 226) rfl rfl) (Graph.row wf s u 137 228 (.bin .mul 22 70) rfl rfl) (Graph.row wf s u 138 229 (.bin .mul 28 76) rfl rfl) (Graph.row wf s u 139 230 (.bin .add 228 229) rfl rfl) (Graph.row wf s u 140 231 (.bin .add 91 230) rfl rfl) (Graph.row wf s u 141 232 (.bin .mul 23 71) rfl rfl) (Graph.row wf s u 142 233 (.bin .mul 29 77) rfl rfl) (Graph.row wf s u 143 234 (.bin .add 232 233) rfl rfl) (Graph.row wf s u 144 235 (.bin .add 91 234) rfl rfl) (Graph.row wf s u 145 236 (.bin .mul 24 72) rfl rfl) (Graph.row wf s u 146 237 (.bin .mul 30 78) rfl rfl) (Graph.row wf s u 147 238 (.bin .add 236 237) rfl rfl) (Graph.row wf s u 148 239 (.bin .add 91 238) rfl rfl) (Graph.row wf s u 149 240 (.bin .add 219 235) rfl rfl) (Graph.row wf s u 150 241 (.bin .add 91 227) rfl rfl) (Graph.row wf s u 151 242 (.bin .add 240 241) rfl rfl) (Graph.row wf s u 152 243 (.bin .add 223 239) rfl rfl) (Graph.row wf s u 153 244 (.bin .add 91 231) rfl rfl) (Graph.row wf s u 154 245 (.bin .add 243 244) rfl rfl) (Graph.row wf s u 155 246 (.bin .add 242 245) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 24 ⟨.ge, 19, 309⟩ rfl) (h.get 25 ⟨.le, 19, 310⟩ rfl) (h.get 26 ⟨.ge, 20, 309⟩ rfl) (h.get 27 ⟨.le, 20, 310⟩ rfl) (h.get 28 ⟨.ge, 21, 309⟩ rfl) (h.get 29 ⟨.le, 21, 310⟩ rfl) (h.get 30 ⟨.ge, 22, 309⟩ rfl) (h.get 31 ⟨.le, 22, 310⟩ rfl) (h.get 32 ⟨.ge, 23, 309⟩ rfl) (h.get 33 ⟨.le, 23, 310⟩ rfl) (h.get 34 ⟨.ge, 24, 309⟩ rfl) (h.get 35 ⟨.le, 24, 310⟩ rfl) (h.get 36 ⟨.ge, 25, 309⟩ rfl) (h.get 37 ⟨.le, 25, 310⟩ rfl) (h.get 38 ⟨.ge, 26, 309⟩ rfl) (h.get 39 ⟨.le, 26, 310⟩ rfl) (h.get 40 ⟨.ge, 27, 309⟩ rfl) (h.get 41 ⟨.le, 27, 310⟩ rfl) (h.get 42 ⟨.ge, 28, 309⟩ rfl) (h.get 43 ⟨.le, 28, 310⟩ rfl) (h.get 44 ⟨.ge, 29, 309⟩ rfl) (h.get 45 ⟨.le, 29, 310⟩ rfl) (h.get 46 ⟨.ge, 30, 309⟩ rfl) (h.get 47 ⟨.le, 30, 310⟩ rfl) (h.get 120 ⟨.ge, 67, 309⟩ rfl) (h.get 121 ⟨.le, 67, 310⟩ rfl) (h.get 122 ⟨.ge, 68, 309⟩ rfl) (h.get 123 ⟨.le, 68, 310⟩ rfl) (h.get 124 ⟨.ge, 69, 309⟩ rfl) (h.get 125 ⟨.le, 69, 310⟩ rfl) (h.get 126 ⟨.ge, 70, 309⟩ rfl) (h.get 127 ⟨.le, 70, 310⟩ rfl) (h.get 128 ⟨.ge, 71, 309⟩ rfl) (h.get 129 ⟨.le, 71, 310⟩ rfl) (h.get 130 ⟨.ge, 72, 309⟩ rfl) (h.get 131 ⟨.le, 72, 310⟩ rfl) (h.get 132 ⟨.ge, 73, 309⟩ rfl) (h.get 133 ⟨.le, 73, 310⟩ rfl) (h.get 134 ⟨.ge, 74, 309⟩ rfl) (h.get 135 ⟨.le, 74, 310⟩ rfl) (h.get 136 ⟨.ge, 75, 309⟩ rfl) (h.get 137 ⟨.le, 75, 310⟩ rfl) (h.get 138 ⟨.ge, 76, 309⟩ rfl) (h.get 139 ⟨.le, 76, 310⟩ rfl) (h.get 140 ⟨.ge, 77, 309⟩ rfl) (h.get 141 ⟨.le, 77, 310⟩ rfl) (h.get 142 ⟨.ge, 78, 309⟩ rfl) (h.get 143 ⟨.le, 78, 310⟩ rfl) (by norm_num)

theorem core15 (u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x247 x248 x249 x250 x251 x252 x253 x254 x255 x256 x257 x258 x259 x260 x261 x262 x263 x264 x265 x266 x267 x268 x269 x270 x271 x272 x273 x274 x275 x276 x277 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex247 : x247 = (u24 * u60))
    (ex248 : x248 = (u30 * u66))
    (ex249 : x249 = (x247 + x248))
    (ex250 : x250 = (x91 + x249))
    (ex251 : x251 = (u25 * u61))
    (ex252 : x252 = (u31 * u67))
    (ex253 : x253 = (x251 + x252))
    (ex254 : x254 = (x91 + x253))
    (ex255 : x255 = (u26 * u62))
    (ex256 : x256 = (u32 * u68))
    (ex257 : x257 = (x255 + x256))
    (ex258 : x258 = (x91 + x257))
    (ex259 : x259 = (u27 * u63))
    (ex260 : x260 = (u33 * u69))
    (ex261 : x261 = (x259 + x260))
    (ex262 : x262 = (x91 + x261))
    (ex263 : x263 = (u28 * u64))
    (ex264 : x264 = (u34 * u70))
    (ex265 : x265 = (x263 + x264))
    (ex266 : x266 = (x91 + x265))
    (ex267 : x267 = (u29 * u65))
    (ex268 : x268 = (u35 * u71))
    (ex269 : x269 = (x267 + x268))
    (ex270 : x270 = (x91 + x269))
    (ex271 : x271 = (x250 + x266))
    (ex272 : x272 = (x91 + x258))
    (ex273 : x273 = (x271 + x272))
    (ex274 : x274 = (x254 + x270))
    (ex275 : x275 = (x91 + x262))
    (ex276 : x276 = (x274 + x275))
    (ex277 : x277 = (x273 + x276))
    (ey0 : y0 = (u24 * u60))
    (ey1 : y1 = (u25 * u61))
    (ey2 : y2 = (u26 * u62))
    (ey3 : y3 = (u27 * u63))
    (ey4 : y4 = (u28 * u64))
    (ey5 : y5 = (u29 * u65))
    (ey6 : y6 = (y0 + y1))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (x277 - y10))
    (ey12 : y12 = (u30 * u66))
    (ey13 : y13 = (u31 * u67))
    (ey14 : y14 = (u32 * u68))
    (ey15 : y15 = (u33 * u69))
    (ey16 : y16 = (u34 * u70))
    (ey17 : y17 = (u35 * u71))
    (ey18 : y18 = (y12 + y13))
    (ey19 : y19 = (y14 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (y16 + y20))
    (ey22 : y22 = (y17 + y21))
    : y11 = y22 := by
  have h48 : x249 = u24*u60 + u30*u66 := by linear_combination ex249 + ex247 + ex248
  have h49 : x253 = u25*u61 + u31*u67 := by linear_combination ex253 + ex251 + ex252
  have h50 : x257 = u26*u62 + u32*u68 := by linear_combination ex257 + ex255 + ex256
  have h51 : x261 = u27*u63 + u33*u69 := by linear_combination ex261 + ex259 + ex260
  have h52 : x265 = u28*u64 + u34*u70 := by linear_combination ex265 + ex263 + ex264
  have h53 : x269 = u29*u65 + u35*u71 := by linear_combination ex269 + ex267 + ex268
  have h54 : x250 = u24*u60 + u30*u66 := by linear_combination ex250 + ex91 + h48
  have h55 : x266 = u28*u64 + u34*u70 := by linear_combination ex266 + ex91 + h52
  have h56 : x271 = u24*u60 + u28*u64 + u30*u66 + u34*u70 := by linear_combination ex271 + h54 + h55
  have h57 : x258 = u26*u62 + u32*u68 := by linear_combination ex258 + ex91 + h50
  have h58 : x272 = u26*u62 + u32*u68 := by linear_combination ex272 + ex91 + h57
  have h59 : x273 = u24*u60 + u26*u62 + u28*u64 + u30*u66 + u32*u68 + u34*u70 := by linear_combination ex273 + h56 + h58
  have h60 : x254 = u25*u61 + u31*u67 := by linear_combination ex254 + ex91 + h49
  have h61 : x270 = u29*u65 + u35*u71 := by linear_combination ex270 + ex91 + h53
  have h62 : x274 = u25*u61 + u29*u65 + u31*u67 + u35*u71 := by linear_combination ex274 + h60 + h61
  have h63 : x262 = u27*u63 + u33*u69 := by linear_combination ex262 + ex91 + h51
  have h64 : x275 = u27*u63 + u33*u69 := by linear_combination ex275 + ex91 + h63
  have h65 : x276 = u25*u61 + u27*u63 + u29*u65 + u31*u67 + u33*u69 + u35*u71 := by linear_combination ex276 + h62 + h64
  have h66 : x277 = u24*u60 + u25*u61 + u26*u62 + u27*u63 + u28*u64 + u29*u65 + u30*u66 + u31*u67 + u32*u68 + u33*u69 + u34*u70 + u35*u71 := by linear_combination ex277 + h59 + h65
  have h67 : y6 = u24*u60 + u25*u61 := by linear_combination ey6 + ey0 + ey1
  have h68 : y7 = u24*u60 + u25*u61 + u26*u62 := by linear_combination ey7 + ey2 + h67
  have h69 : y8 = u24*u60 + u25*u61 + u26*u62 + u27*u63 := by linear_combination ey8 + ey3 + h68
  have h70 : y9 = u24*u60 + u25*u61 + u26*u62 + u27*u63 + u28*u64 := by linear_combination ey9 + ey4 + h69
  have h71 : y10 = u24*u60 + u25*u61 + u26*u62 + u27*u63 + u28*u64 + u29*u65 := by linear_combination ey10 + ey5 + h70
  have h72 : y18 = u30*u66 + u31*u67 := by linear_combination ey18 + ey12 + ey13
  have h73 : y19 = u30*u66 + u31*u67 + u32*u68 := by linear_combination ey19 + ey14 + h72
  have h74 : y20 = u30*u66 + u31*u67 + u32*u68 + u33*u69 := by linear_combination ey20 + ey15 + h73
  have h75 : y21 = u30*u66 + u31*u67 + u32*u68 + u33*u69 + u34*u70 := by linear_combination ey21 + ey16 + h74
  have h76 : y11 = u30*u66 + u31*u67 + u32*u68 + u33*u69 + u34*u70 + u35*u71 := by linear_combination ey11 + h66 - h71
  have h77 : y22 = u30*u66 + u31*u67 + u32*u68 + u33*u69 + u34*u70 + u35*u71 := by linear_combination ey22 + ey17 + h75
  have h78 : y11 = y22 := by linear_combination h76 - h77
  exact h78

/-- w22 side balance -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((n 5) - (((u 29) * (u 65)) + (((u 28) * (u 64)) + (((u 27) * (u 63)) + (((u 26) * (u 62)) + (((u 24) * (u 60)) + ((u 25) * (u 61)))))))) = (((u 35) * (u 71)) + (((u 34) * (u 70)) + (((u 33) * (u 69)) + (((u 32) * (u 68)) + (((u 30) * (u 66)) + ((u 31) * (u 67)))))))

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.input wf s u 29 36 rfl rfl), ← (Graph.input wf s u 65 72 rfl rfl), ← (Graph.input wf s u 28 35 rfl rfl), ← (Graph.input wf s u 64 71 rfl rfl), ← (Graph.input wf s u 27 34 rfl rfl), ← (Graph.input wf s u 63 70 rfl rfl), ← (Graph.input wf s u 26 33 rfl rfl), ← (Graph.input wf s u 62 69 rfl rfl), ← (Graph.input wf s u 24 31 rfl rfl), ← (Graph.input wf s u 60 67 rfl rfl), ← (Graph.input wf s u 25 32 rfl rfl), ← (Graph.input wf s u 61 68 rfl rfl), ← (Graph.input wf s u 35 42 rfl rfl), ← (Graph.input wf s u 71 78 rfl rfl), ← (Graph.input wf s u 34 41 rfl rfl), ← (Graph.input wf s u 70 77 rfl rfl), ← (Graph.input wf s u 33 40 rfl rfl), ← (Graph.input wf s u 69 76 rfl rfl), ← (Graph.input wf s u 32 39 rfl rfl), ← (Graph.input wf s u 68 75 rfl rfl), ← (Graph.input wf s u 30 37 rfl rfl), ← (Graph.input wf s u 66 73 rfl rfl), ← (Graph.input wf s u 31 38 rfl rfl), ← (Graph.input wf s u 67 74 rfl rfl)]
  exact core15 (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 247) (g.valR s u 248) (g.valR s u 249) (g.valR s u 250) (g.valR s u 251) (g.valR s u 252) (g.valR s u 253) (g.valR s u 254) (g.valR s u 255) (g.valR s u 256) (g.valR s u 257) (g.valR s u 258) (g.valR s u 259) (g.valR s u 260) (g.valR s u 261) (g.valR s u 262) (g.valR s u 263) (g.valR s u 264) (g.valR s u 265) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 269) (g.valR s u 270) (g.valR s u 271) (g.valR s u 272) (g.valR s u 273) (g.valR s u 274) (g.valR s u 275) (g.valR s u 276) (g.valR s u 277) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 156 247 (.bin .mul 31 67) rfl rfl) (Graph.row wf s u 157 248 (.bin .mul 37 73) rfl rfl) (Graph.row wf s u 158 249 (.bin .add 247 248) rfl rfl) (Graph.row wf s u 159 250 (.bin .add 91 249) rfl rfl) (Graph.row wf s u 160 251 (.bin .mul 32 68) rfl rfl) (Graph.row wf s u 161 252 (.bin .mul 38 74) rfl rfl) (Graph.row wf s u 162 253 (.bin .add 251 252) rfl rfl) (Graph.row wf s u 163 254 (.bin .add 91 253) rfl rfl) (Graph.row wf s u 164 255 (.bin .mul 33 69) rfl rfl) (Graph.row wf s u 165 256 (.bin .mul 39 75) rfl rfl) (Graph.row wf s u 166 257 (.bin .add 255 256) rfl rfl) (Graph.row wf s u 167 258 (.bin .add 91 257) rfl rfl) (Graph.row wf s u 168 259 (.bin .mul 34 70) rfl rfl) (Graph.row wf s u 169 260 (.bin .mul 40 76) rfl rfl) (Graph.row wf s u 170 261 (.bin .add 259 260) rfl rfl) (Graph.row wf s u 171 262 (.bin .add 91 261) rfl rfl) (Graph.row wf s u 172 263 (.bin .mul 35 71) rfl rfl) (Graph.row wf s u 173 264 (.bin .mul 41 77) rfl rfl) (Graph.row wf s u 174 265 (.bin .add 263 264) rfl rfl) (Graph.row wf s u 175 266 (.bin .add 91 265) rfl rfl) (Graph.row wf s u 176 267 (.bin .mul 36 72) rfl rfl) (Graph.row wf s u 177 268 (.bin .mul 42 78) rfl rfl) (Graph.row wf s u 178 269 (.bin .add 267 268) rfl rfl) (Graph.row wf s u 179 270 (.bin .add 91 269) rfl rfl) (Graph.row wf s u 180 271 (.bin .add 250 266) rfl rfl) (Graph.row wf s u 181 272 (.bin .add 91 258) rfl rfl) (Graph.row wf s u 182 273 (.bin .add 271 272) rfl rfl) (Graph.row wf s u 183 274 (.bin .add 254 270) rfl rfl) (Graph.row wf s u 184 275 (.bin .add 91 262) rfl rfl) (Graph.row wf s u 185 276 (.bin .add 274 275) rfl rfl) (Graph.row wf s u 186 277 (.bin .add 273 276) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core16 (u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x247 x248 x249 x250 x251 x252 x253 x254 x255 x256 x257 x258 x259 x260 x261 x262 x263 x264 x265 x266 x267 x268 x269 x270 x271 x272 x273 x274 x275 x276 x277 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex247 : x247 = (u24 * u60))
    (ex248 : x248 = (u30 * u66))
    (ex249 : x249 = (x247 + x248))
    (ex250 : x250 = (x91 + x249))
    (ex251 : x251 = (u25 * u61))
    (ex252 : x252 = (u31 * u67))
    (ex253 : x253 = (x251 + x252))
    (ex254 : x254 = (x91 + x253))
    (ex255 : x255 = (u26 * u62))
    (ex256 : x256 = (u32 * u68))
    (ex257 : x257 = (x255 + x256))
    (ex258 : x258 = (x91 + x257))
    (ex259 : x259 = (u27 * u63))
    (ex260 : x260 = (u33 * u69))
    (ex261 : x261 = (x259 + x260))
    (ex262 : x262 = (x91 + x261))
    (ex263 : x263 = (u28 * u64))
    (ex264 : x264 = (u34 * u70))
    (ex265 : x265 = (x263 + x264))
    (ex266 : x266 = (x91 + x265))
    (ex267 : x267 = (u29 * u65))
    (ex268 : x268 = (u35 * u71))
    (ex269 : x269 = (x267 + x268))
    (ex270 : x270 = (x91 + x269))
    (ex271 : x271 = (x250 + x266))
    (ex272 : x272 = (x91 + x258))
    (ex273 : x273 = (x271 + x272))
    (ex274 : x274 = (x254 + x270))
    (ex275 : x275 = (x91 + x262))
    (ex276 : x276 = (x274 + x275))
    (ex277 : x277 = (x273 + x276))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g48 : x309 ≤ u24 + ((0:ℕ):ℝ)/2^0)
    (g49 : u24 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g50 : x309 ≤ u25 + ((0:ℕ):ℝ)/2^0)
    (g51 : u25 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g52 : x309 ≤ u26 + ((0:ℕ):ℝ)/2^0)
    (g53 : u26 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g54 : x309 ≤ u27 + ((0:ℕ):ℝ)/2^0)
    (g55 : u27 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g56 : x309 ≤ u28 + ((0:ℕ):ℝ)/2^0)
    (g57 : u28 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g58 : x309 ≤ u29 + ((0:ℕ):ℝ)/2^0)
    (g59 : u29 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g60 : x309 ≤ u30 + ((0:ℕ):ℝ)/2^0)
    (g61 : u30 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g62 : x309 ≤ u31 + ((0:ℕ):ℝ)/2^0)
    (g63 : u31 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g64 : x309 ≤ u32 + ((0:ℕ):ℝ)/2^0)
    (g65 : u32 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g66 : x309 ≤ u33 + ((0:ℕ):ℝ)/2^0)
    (g67 : u33 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g68 : x309 ≤ u34 + ((0:ℕ):ℝ)/2^0)
    (g69 : u34 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g70 : x309 ≤ u35 + ((0:ℕ):ℝ)/2^0)
    (g71 : u35 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g120 : x309 ≤ u60 + ((0:ℕ):ℝ)/2^0)
    (g121 : u60 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g122 : x309 ≤ u61 + ((0:ℕ):ℝ)/2^0)
    (g123 : u61 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g124 : x309 ≤ u62 + ((0:ℕ):ℝ)/2^0)
    (g125 : u62 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g126 : x309 ≤ u63 + ((0:ℕ):ℝ)/2^0)
    (g127 : u63 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g128 : x309 ≤ u64 + ((0:ℕ):ℝ)/2^0)
    (g129 : u64 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g130 : x309 ≤ u65 + ((0:ℕ):ℝ)/2^0)
    (g131 : u65 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g132 : x309 ≤ u66 + ((0:ℕ):ℝ)/2^0)
    (g133 : u66 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g134 : x309 ≤ u67 + ((0:ℕ):ℝ)/2^0)
    (g135 : u67 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g136 : x309 ≤ u68 + ((0:ℕ):ℝ)/2^0)
    (g137 : u68 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g138 : x309 ≤ u69 + ((0:ℕ):ℝ)/2^0)
    (g139 : u69 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g140 : x309 ≤ u70 + ((0:ℕ):ℝ)/2^0)
    (g141 : u70 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g142 : x309 ≤ u71 + ((0:ℕ):ℝ)/2^0)
    (g143 : u71 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-192:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x277 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u24 := by linear_combination g48 - ex309
  have bd2 : u24 ≤ (4:ℝ) := by linear_combination g49 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u24| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u60 := by linear_combination g120 - ex309
  have bd7 : u60 ≤ (4:ℝ) := by linear_combination g121 + ex310
  have bd8 : |u60| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x247| ≤ (16:ℝ) := by rw [ex247, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u30 := by linear_combination g60 - ex309
  have bd12 : u30 ≤ (4:ℝ) := by linear_combination g61 + ex310
  have bd13 : |u30| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u66 := by linear_combination g132 - ex309
  have bd15 : u66 ≤ (4:ℝ) := by linear_combination g133 + ex310
  have bd16 : |u66| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x248| ≤ (16:ℝ) := by rw [ex248, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x249| ≤ (32:ℝ) := by rw [ex249]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x250| ≤ (32:ℝ) := by rw [ex250]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u28 := by linear_combination g56 - ex309
  have bd23 : u28 ≤ (4:ℝ) := by linear_combination g57 + ex310
  have bd24 : |u28| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u64 := by linear_combination g128 - ex309
  have bd26 : u64 ≤ (4:ℝ) := by linear_combination g129 + ex310
  have bd27 : |u64| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x263| ≤ (16:ℝ) := by rw [ex263, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u34 := by linear_combination g68 - ex309
  have bd30 : u34 ≤ (4:ℝ) := by linear_combination g69 + ex310
  have bd31 : |u34| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u70 := by linear_combination g140 - ex309
  have bd33 : u70 ≤ (4:ℝ) := by linear_combination g141 + ex310
  have bd34 : |u70| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x264| ≤ (16:ℝ) := by rw [ex264, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x265| ≤ (32:ℝ) := by rw [ex265]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x266| ≤ (32:ℝ) := by rw [ex266]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x271| ≤ (64:ℝ) := by rw [ex271]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u26 := by linear_combination g52 - ex309
  have bd41 : u26 ≤ (4:ℝ) := by linear_combination g53 + ex310
  have bd42 : |u26| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u62 := by linear_combination g124 - ex309
  have bd44 : u62 ≤ (4:ℝ) := by linear_combination g125 + ex310
  have bd45 : |u62| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x255| ≤ (16:ℝ) := by rw [ex255, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u32 := by linear_combination g64 - ex309
  have bd48 : u32 ≤ (4:ℝ) := by linear_combination g65 + ex310
  have bd49 : |u32| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u68 := by linear_combination g136 - ex309
  have bd51 : u68 ≤ (4:ℝ) := by linear_combination g137 + ex310
  have bd52 : |u68| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x256| ≤ (16:ℝ) := by rw [ex256, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x257| ≤ (32:ℝ) := by rw [ex257]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x258| ≤ (32:ℝ) := by rw [ex258]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x272| ≤ (32:ℝ) := by rw [ex272]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x273| ≤ (96:ℝ) := by rw [ex273]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u25 := by linear_combination g50 - ex309
  have bd60 : u25 ≤ (4:ℝ) := by linear_combination g51 + ex310
  have bd61 : |u25| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u61 := by linear_combination g122 - ex309
  have bd63 : u61 ≤ (4:ℝ) := by linear_combination g123 + ex310
  have bd64 : |u61| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x251| ≤ (16:ℝ) := by rw [ex251, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u31 := by linear_combination g62 - ex309
  have bd67 : u31 ≤ (4:ℝ) := by linear_combination g63 + ex310
  have bd68 : |u31| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u67 := by linear_combination g134 - ex309
  have bd70 : u67 ≤ (4:ℝ) := by linear_combination g135 + ex310
  have bd71 : |u67| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x252| ≤ (16:ℝ) := by rw [ex252, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x253| ≤ (32:ℝ) := by rw [ex253]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x254| ≤ (32:ℝ) := by rw [ex254]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u29 := by linear_combination g58 - ex309
  have bd76 : u29 ≤ (4:ℝ) := by linear_combination g59 + ex310
  have bd77 : |u29| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u65 := by linear_combination g130 - ex309
  have bd79 : u65 ≤ (4:ℝ) := by linear_combination g131 + ex310
  have bd80 : |u65| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x267| ≤ (16:ℝ) := by rw [ex267, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u35 := by linear_combination g70 - ex309
  have bd83 : u35 ≤ (4:ℝ) := by linear_combination g71 + ex310
  have bd84 : |u35| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u71 := by linear_combination g142 - ex309
  have bd86 : u71 ≤ (4:ℝ) := by linear_combination g143 + ex310
  have bd87 : |u71| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x268| ≤ (16:ℝ) := by rw [ex268, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x269| ≤ (32:ℝ) := by rw [ex269]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x270| ≤ (32:ℝ) := by rw [ex270]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x274| ≤ (64:ℝ) := by rw [ex274]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u27 := by linear_combination g54 - ex309
  have bd93 : u27 ≤ (4:ℝ) := by linear_combination g55 + ex310
  have bd94 : |u27| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u63 := by linear_combination g126 - ex309
  have bd96 : u63 ≤ (4:ℝ) := by linear_combination g127 + ex310
  have bd97 : |u63| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x259| ≤ (16:ℝ) := by rw [ex259, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u33 := by linear_combination g66 - ex309
  have bd100 : u33 ≤ (4:ℝ) := by linear_combination g67 + ex310
  have bd101 : |u33| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u69 := by linear_combination g138 - ex309
  have bd103 : u69 ≤ (4:ℝ) := by linear_combination g139 + ex310
  have bd104 : |u69| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x260| ≤ (16:ℝ) := by rw [ex260, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x261| ≤ (32:ℝ) := by rw [ex261]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x262| ≤ (32:ℝ) := by rw [ex262]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x275| ≤ (32:ℝ) := by rw [ex275]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x276| ≤ (96:ℝ) := by rw [ex276]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x277| ≤ (192:ℝ) := by rw [ex277]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans (by rw [ey0]; norm_num) (abs_le.mp bd111).1

/-- w22 lower bound -/
def Fact16 (s u n : Nat → ℝ) : Prop := (-192:ℝ) ≤ (n 5)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  exact core16 (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 247) (g.valR s u 248) (g.valR s u 249) (g.valR s u 250) (g.valR s u 251) (g.valR s u 252) (g.valR s u 253) (g.valR s u 254) (g.valR s u 255) (g.valR s u 256) (g.valR s u 257) (g.valR s u 258) (g.valR s u 259) (g.valR s u 260) (g.valR s u 261) (g.valR s u 262) (g.valR s u 263) (g.valR s u 264) (g.valR s u 265) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 269) (g.valR s u 270) (g.valR s u 271) (g.valR s u 272) (g.valR s u 273) (g.valR s u 274) (g.valR s u 275) (g.valR s u 276) (g.valR s u 277) (g.valR s u 309) (g.valR s u 310) (-192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 156 247 (.bin .mul 31 67) rfl rfl) (Graph.row wf s u 157 248 (.bin .mul 37 73) rfl rfl) (Graph.row wf s u 158 249 (.bin .add 247 248) rfl rfl) (Graph.row wf s u 159 250 (.bin .add 91 249) rfl rfl) (Graph.row wf s u 160 251 (.bin .mul 32 68) rfl rfl) (Graph.row wf s u 161 252 (.bin .mul 38 74) rfl rfl) (Graph.row wf s u 162 253 (.bin .add 251 252) rfl rfl) (Graph.row wf s u 163 254 (.bin .add 91 253) rfl rfl) (Graph.row wf s u 164 255 (.bin .mul 33 69) rfl rfl) (Graph.row wf s u 165 256 (.bin .mul 39 75) rfl rfl) (Graph.row wf s u 166 257 (.bin .add 255 256) rfl rfl) (Graph.row wf s u 167 258 (.bin .add 91 257) rfl rfl) (Graph.row wf s u 168 259 (.bin .mul 34 70) rfl rfl) (Graph.row wf s u 169 260 (.bin .mul 40 76) rfl rfl) (Graph.row wf s u 170 261 (.bin .add 259 260) rfl rfl) (Graph.row wf s u 171 262 (.bin .add 91 261) rfl rfl) (Graph.row wf s u 172 263 (.bin .mul 35 71) rfl rfl) (Graph.row wf s u 173 264 (.bin .mul 41 77) rfl rfl) (Graph.row wf s u 174 265 (.bin .add 263 264) rfl rfl) (Graph.row wf s u 175 266 (.bin .add 91 265) rfl rfl) (Graph.row wf s u 176 267 (.bin .mul 36 72) rfl rfl) (Graph.row wf s u 177 268 (.bin .mul 42 78) rfl rfl) (Graph.row wf s u 178 269 (.bin .add 267 268) rfl rfl) (Graph.row wf s u 179 270 (.bin .add 91 269) rfl rfl) (Graph.row wf s u 180 271 (.bin .add 250 266) rfl rfl) (Graph.row wf s u 181 272 (.bin .add 91 258) rfl rfl) (Graph.row wf s u 182 273 (.bin .add 271 272) rfl rfl) (Graph.row wf s u 183 274 (.bin .add 254 270) rfl rfl) (Graph.row wf s u 184 275 (.bin .add 91 262) rfl rfl) (Graph.row wf s u 185 276 (.bin .add 274 275) rfl rfl) (Graph.row wf s u 186 277 (.bin .add 273 276) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 48 ⟨.ge, 31, 309⟩ rfl) (h.get 49 ⟨.le, 31, 310⟩ rfl) (h.get 50 ⟨.ge, 32, 309⟩ rfl) (h.get 51 ⟨.le, 32, 310⟩ rfl) (h.get 52 ⟨.ge, 33, 309⟩ rfl) (h.get 53 ⟨.le, 33, 310⟩ rfl) (h.get 54 ⟨.ge, 34, 309⟩ rfl) (h.get 55 ⟨.le, 34, 310⟩ rfl) (h.get 56 ⟨.ge, 35, 309⟩ rfl) (h.get 57 ⟨.le, 35, 310⟩ rfl) (h.get 58 ⟨.ge, 36, 309⟩ rfl) (h.get 59 ⟨.le, 36, 310⟩ rfl) (h.get 60 ⟨.ge, 37, 309⟩ rfl) (h.get 61 ⟨.le, 37, 310⟩ rfl) (h.get 62 ⟨.ge, 38, 309⟩ rfl) (h.get 63 ⟨.le, 38, 310⟩ rfl) (h.get 64 ⟨.ge, 39, 309⟩ rfl) (h.get 65 ⟨.le, 39, 310⟩ rfl) (h.get 66 ⟨.ge, 40, 309⟩ rfl) (h.get 67 ⟨.le, 40, 310⟩ rfl) (h.get 68 ⟨.ge, 41, 309⟩ rfl) (h.get 69 ⟨.le, 41, 310⟩ rfl) (h.get 70 ⟨.ge, 42, 309⟩ rfl) (h.get 71 ⟨.le, 42, 310⟩ rfl) (h.get 120 ⟨.ge, 67, 309⟩ rfl) (h.get 121 ⟨.le, 67, 310⟩ rfl) (h.get 122 ⟨.ge, 68, 309⟩ rfl) (h.get 123 ⟨.le, 68, 310⟩ rfl) (h.get 124 ⟨.ge, 69, 309⟩ rfl) (h.get 125 ⟨.le, 69, 310⟩ rfl) (h.get 126 ⟨.ge, 70, 309⟩ rfl) (h.get 127 ⟨.le, 70, 310⟩ rfl) (h.get 128 ⟨.ge, 71, 309⟩ rfl) (h.get 129 ⟨.le, 71, 310⟩ rfl) (h.get 130 ⟨.ge, 72, 309⟩ rfl) (h.get 131 ⟨.le, 72, 310⟩ rfl) (h.get 132 ⟨.ge, 73, 309⟩ rfl) (h.get 133 ⟨.le, 73, 310⟩ rfl) (h.get 134 ⟨.ge, 74, 309⟩ rfl) (h.get 135 ⟨.le, 74, 310⟩ rfl) (h.get 136 ⟨.ge, 75, 309⟩ rfl) (h.get 137 ⟨.le, 75, 310⟩ rfl) (h.get 138 ⟨.ge, 76, 309⟩ rfl) (h.get 139 ⟨.le, 76, 310⟩ rfl) (h.get 140 ⟨.ge, 77, 309⟩ rfl) (h.get 141 ⟨.le, 77, 310⟩ rfl) (h.get 142 ⟨.ge, 78, 309⟩ rfl) (h.get 143 ⟨.le, 78, 310⟩ rfl) (by norm_num)

theorem core17 (u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x247 x248 x249 x250 x251 x252 x253 x254 x255 x256 x257 x258 x259 x260 x261 x262 x263 x264 x265 x266 x267 x268 x269 x270 x271 x272 x273 x274 x275 x276 x277 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex247 : x247 = (u24 * u60))
    (ex248 : x248 = (u30 * u66))
    (ex249 : x249 = (x247 + x248))
    (ex250 : x250 = (x91 + x249))
    (ex251 : x251 = (u25 * u61))
    (ex252 : x252 = (u31 * u67))
    (ex253 : x253 = (x251 + x252))
    (ex254 : x254 = (x91 + x253))
    (ex255 : x255 = (u26 * u62))
    (ex256 : x256 = (u32 * u68))
    (ex257 : x257 = (x255 + x256))
    (ex258 : x258 = (x91 + x257))
    (ex259 : x259 = (u27 * u63))
    (ex260 : x260 = (u33 * u69))
    (ex261 : x261 = (x259 + x260))
    (ex262 : x262 = (x91 + x261))
    (ex263 : x263 = (u28 * u64))
    (ex264 : x264 = (u34 * u70))
    (ex265 : x265 = (x263 + x264))
    (ex266 : x266 = (x91 + x265))
    (ex267 : x267 = (u29 * u65))
    (ex268 : x268 = (u35 * u71))
    (ex269 : x269 = (x267 + x268))
    (ex270 : x270 = (x91 + x269))
    (ex271 : x271 = (x250 + x266))
    (ex272 : x272 = (x91 + x258))
    (ex273 : x273 = (x271 + x272))
    (ex274 : x274 = (x254 + x270))
    (ex275 : x275 = (x91 + x262))
    (ex276 : x276 = (x274 + x275))
    (ex277 : x277 = (x273 + x276))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g48 : x309 ≤ u24 + ((0:ℕ):ℝ)/2^0)
    (g49 : u24 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g50 : x309 ≤ u25 + ((0:ℕ):ℝ)/2^0)
    (g51 : u25 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g52 : x309 ≤ u26 + ((0:ℕ):ℝ)/2^0)
    (g53 : u26 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g54 : x309 ≤ u27 + ((0:ℕ):ℝ)/2^0)
    (g55 : u27 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g56 : x309 ≤ u28 + ((0:ℕ):ℝ)/2^0)
    (g57 : u28 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g58 : x309 ≤ u29 + ((0:ℕ):ℝ)/2^0)
    (g59 : u29 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g60 : x309 ≤ u30 + ((0:ℕ):ℝ)/2^0)
    (g61 : u30 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g62 : x309 ≤ u31 + ((0:ℕ):ℝ)/2^0)
    (g63 : u31 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g64 : x309 ≤ u32 + ((0:ℕ):ℝ)/2^0)
    (g65 : u32 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g66 : x309 ≤ u33 + ((0:ℕ):ℝ)/2^0)
    (g67 : u33 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g68 : x309 ≤ u34 + ((0:ℕ):ℝ)/2^0)
    (g69 : u34 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g70 : x309 ≤ u35 + ((0:ℕ):ℝ)/2^0)
    (g71 : u35 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g120 : x309 ≤ u60 + ((0:ℕ):ℝ)/2^0)
    (g121 : u60 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g122 : x309 ≤ u61 + ((0:ℕ):ℝ)/2^0)
    (g123 : u61 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g124 : x309 ≤ u62 + ((0:ℕ):ℝ)/2^0)
    (g125 : u62 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g126 : x309 ≤ u63 + ((0:ℕ):ℝ)/2^0)
    (g127 : u63 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g128 : x309 ≤ u64 + ((0:ℕ):ℝ)/2^0)
    (g129 : u64 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g130 : x309 ≤ u65 + ((0:ℕ):ℝ)/2^0)
    (g131 : u65 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g132 : x309 ≤ u66 + ((0:ℕ):ℝ)/2^0)
    (g133 : u66 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g134 : x309 ≤ u67 + ((0:ℕ):ℝ)/2^0)
    (g135 : u67 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g136 : x309 ≤ u68 + ((0:ℕ):ℝ)/2^0)
    (g137 : u68 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g138 : x309 ≤ u69 + ((0:ℕ):ℝ)/2^0)
    (g139 : u69 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g140 : x309 ≤ u70 + ((0:ℕ):ℝ)/2^0)
    (g141 : u70 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g142 : x309 ≤ u71 + ((0:ℕ):ℝ)/2^0)
    (g143 : u71 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((192:ℤ):ℝ)/((1:ℕ):ℝ))
    : x277 ≤ y0 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u24 := by linear_combination g48 - ex309
  have bd2 : u24 ≤ (4:ℝ) := by linear_combination g49 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u24| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u60 := by linear_combination g120 - ex309
  have bd7 : u60 ≤ (4:ℝ) := by linear_combination g121 + ex310
  have bd8 : |u60| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x247| ≤ (16:ℝ) := by rw [ex247, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u30 := by linear_combination g60 - ex309
  have bd12 : u30 ≤ (4:ℝ) := by linear_combination g61 + ex310
  have bd13 : |u30| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u66 := by linear_combination g132 - ex309
  have bd15 : u66 ≤ (4:ℝ) := by linear_combination g133 + ex310
  have bd16 : |u66| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x248| ≤ (16:ℝ) := by rw [ex248, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x249| ≤ (32:ℝ) := by rw [ex249]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x250| ≤ (32:ℝ) := by rw [ex250]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u28 := by linear_combination g56 - ex309
  have bd23 : u28 ≤ (4:ℝ) := by linear_combination g57 + ex310
  have bd24 : |u28| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u64 := by linear_combination g128 - ex309
  have bd26 : u64 ≤ (4:ℝ) := by linear_combination g129 + ex310
  have bd27 : |u64| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x263| ≤ (16:ℝ) := by rw [ex263, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u34 := by linear_combination g68 - ex309
  have bd30 : u34 ≤ (4:ℝ) := by linear_combination g69 + ex310
  have bd31 : |u34| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u70 := by linear_combination g140 - ex309
  have bd33 : u70 ≤ (4:ℝ) := by linear_combination g141 + ex310
  have bd34 : |u70| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x264| ≤ (16:ℝ) := by rw [ex264, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x265| ≤ (32:ℝ) := by rw [ex265]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x266| ≤ (32:ℝ) := by rw [ex266]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x271| ≤ (64:ℝ) := by rw [ex271]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u26 := by linear_combination g52 - ex309
  have bd41 : u26 ≤ (4:ℝ) := by linear_combination g53 + ex310
  have bd42 : |u26| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u62 := by linear_combination g124 - ex309
  have bd44 : u62 ≤ (4:ℝ) := by linear_combination g125 + ex310
  have bd45 : |u62| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x255| ≤ (16:ℝ) := by rw [ex255, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u32 := by linear_combination g64 - ex309
  have bd48 : u32 ≤ (4:ℝ) := by linear_combination g65 + ex310
  have bd49 : |u32| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u68 := by linear_combination g136 - ex309
  have bd51 : u68 ≤ (4:ℝ) := by linear_combination g137 + ex310
  have bd52 : |u68| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x256| ≤ (16:ℝ) := by rw [ex256, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x257| ≤ (32:ℝ) := by rw [ex257]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x258| ≤ (32:ℝ) := by rw [ex258]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x272| ≤ (32:ℝ) := by rw [ex272]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x273| ≤ (96:ℝ) := by rw [ex273]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u25 := by linear_combination g50 - ex309
  have bd60 : u25 ≤ (4:ℝ) := by linear_combination g51 + ex310
  have bd61 : |u25| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u61 := by linear_combination g122 - ex309
  have bd63 : u61 ≤ (4:ℝ) := by linear_combination g123 + ex310
  have bd64 : |u61| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x251| ≤ (16:ℝ) := by rw [ex251, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u31 := by linear_combination g62 - ex309
  have bd67 : u31 ≤ (4:ℝ) := by linear_combination g63 + ex310
  have bd68 : |u31| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u67 := by linear_combination g134 - ex309
  have bd70 : u67 ≤ (4:ℝ) := by linear_combination g135 + ex310
  have bd71 : |u67| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x252| ≤ (16:ℝ) := by rw [ex252, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x253| ≤ (32:ℝ) := by rw [ex253]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x254| ≤ (32:ℝ) := by rw [ex254]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u29 := by linear_combination g58 - ex309
  have bd76 : u29 ≤ (4:ℝ) := by linear_combination g59 + ex310
  have bd77 : |u29| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u65 := by linear_combination g130 - ex309
  have bd79 : u65 ≤ (4:ℝ) := by linear_combination g131 + ex310
  have bd80 : |u65| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x267| ≤ (16:ℝ) := by rw [ex267, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u35 := by linear_combination g70 - ex309
  have bd83 : u35 ≤ (4:ℝ) := by linear_combination g71 + ex310
  have bd84 : |u35| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u71 := by linear_combination g142 - ex309
  have bd86 : u71 ≤ (4:ℝ) := by linear_combination g143 + ex310
  have bd87 : |u71| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x268| ≤ (16:ℝ) := by rw [ex268, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x269| ≤ (32:ℝ) := by rw [ex269]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x270| ≤ (32:ℝ) := by rw [ex270]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x274| ≤ (64:ℝ) := by rw [ex274]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u27 := by linear_combination g54 - ex309
  have bd93 : u27 ≤ (4:ℝ) := by linear_combination g55 + ex310
  have bd94 : |u27| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u63 := by linear_combination g126 - ex309
  have bd96 : u63 ≤ (4:ℝ) := by linear_combination g127 + ex310
  have bd97 : |u63| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x259| ≤ (16:ℝ) := by rw [ex259, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u33 := by linear_combination g66 - ex309
  have bd100 : u33 ≤ (4:ℝ) := by linear_combination g67 + ex310
  have bd101 : |u33| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u69 := by linear_combination g138 - ex309
  have bd103 : u69 ≤ (4:ℝ) := by linear_combination g139 + ex310
  have bd104 : |u69| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x260| ≤ (16:ℝ) := by rw [ex260, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x261| ≤ (32:ℝ) := by rw [ex261]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x262| ≤ (32:ℝ) := by rw [ex262]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x275| ≤ (32:ℝ) := by rw [ex275]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x276| ≤ (96:ℝ) := by rw [ex276]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x277| ≤ (192:ℝ) := by rw [ex277]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans ((le_abs_self _).trans bd111) (by rw [ey0]; norm_num)

/-- w22 upper bound -/
def Fact17 (s u n : Nat → ℝ) : Prop := (n 5) ≤ (192:ℝ)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  exact core17 (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 247) (g.valR s u 248) (g.valR s u 249) (g.valR s u 250) (g.valR s u 251) (g.valR s u 252) (g.valR s u 253) (g.valR s u 254) (g.valR s u 255) (g.valR s u 256) (g.valR s u 257) (g.valR s u 258) (g.valR s u 259) (g.valR s u 260) (g.valR s u 261) (g.valR s u 262) (g.valR s u 263) (g.valR s u 264) (g.valR s u 265) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 269) (g.valR s u 270) (g.valR s u 271) (g.valR s u 272) (g.valR s u 273) (g.valR s u 274) (g.valR s u 275) (g.valR s u 276) (g.valR s u 277) (g.valR s u 309) (g.valR s u 310) (192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 156 247 (.bin .mul 31 67) rfl rfl) (Graph.row wf s u 157 248 (.bin .mul 37 73) rfl rfl) (Graph.row wf s u 158 249 (.bin .add 247 248) rfl rfl) (Graph.row wf s u 159 250 (.bin .add 91 249) rfl rfl) (Graph.row wf s u 160 251 (.bin .mul 32 68) rfl rfl) (Graph.row wf s u 161 252 (.bin .mul 38 74) rfl rfl) (Graph.row wf s u 162 253 (.bin .add 251 252) rfl rfl) (Graph.row wf s u 163 254 (.bin .add 91 253) rfl rfl) (Graph.row wf s u 164 255 (.bin .mul 33 69) rfl rfl) (Graph.row wf s u 165 256 (.bin .mul 39 75) rfl rfl) (Graph.row wf s u 166 257 (.bin .add 255 256) rfl rfl) (Graph.row wf s u 167 258 (.bin .add 91 257) rfl rfl) (Graph.row wf s u 168 259 (.bin .mul 34 70) rfl rfl) (Graph.row wf s u 169 260 (.bin .mul 40 76) rfl rfl) (Graph.row wf s u 170 261 (.bin .add 259 260) rfl rfl) (Graph.row wf s u 171 262 (.bin .add 91 261) rfl rfl) (Graph.row wf s u 172 263 (.bin .mul 35 71) rfl rfl) (Graph.row wf s u 173 264 (.bin .mul 41 77) rfl rfl) (Graph.row wf s u 174 265 (.bin .add 263 264) rfl rfl) (Graph.row wf s u 175 266 (.bin .add 91 265) rfl rfl) (Graph.row wf s u 176 267 (.bin .mul 36 72) rfl rfl) (Graph.row wf s u 177 268 (.bin .mul 42 78) rfl rfl) (Graph.row wf s u 178 269 (.bin .add 267 268) rfl rfl) (Graph.row wf s u 179 270 (.bin .add 91 269) rfl rfl) (Graph.row wf s u 180 271 (.bin .add 250 266) rfl rfl) (Graph.row wf s u 181 272 (.bin .add 91 258) rfl rfl) (Graph.row wf s u 182 273 (.bin .add 271 272) rfl rfl) (Graph.row wf s u 183 274 (.bin .add 254 270) rfl rfl) (Graph.row wf s u 184 275 (.bin .add 91 262) rfl rfl) (Graph.row wf s u 185 276 (.bin .add 274 275) rfl rfl) (Graph.row wf s u 186 277 (.bin .add 273 276) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 48 ⟨.ge, 31, 309⟩ rfl) (h.get 49 ⟨.le, 31, 310⟩ rfl) (h.get 50 ⟨.ge, 32, 309⟩ rfl) (h.get 51 ⟨.le, 32, 310⟩ rfl) (h.get 52 ⟨.ge, 33, 309⟩ rfl) (h.get 53 ⟨.le, 33, 310⟩ rfl) (h.get 54 ⟨.ge, 34, 309⟩ rfl) (h.get 55 ⟨.le, 34, 310⟩ rfl) (h.get 56 ⟨.ge, 35, 309⟩ rfl) (h.get 57 ⟨.le, 35, 310⟩ rfl) (h.get 58 ⟨.ge, 36, 309⟩ rfl) (h.get 59 ⟨.le, 36, 310⟩ rfl) (h.get 60 ⟨.ge, 37, 309⟩ rfl) (h.get 61 ⟨.le, 37, 310⟩ rfl) (h.get 62 ⟨.ge, 38, 309⟩ rfl) (h.get 63 ⟨.le, 38, 310⟩ rfl) (h.get 64 ⟨.ge, 39, 309⟩ rfl) (h.get 65 ⟨.le, 39, 310⟩ rfl) (h.get 66 ⟨.ge, 40, 309⟩ rfl) (h.get 67 ⟨.le, 40, 310⟩ rfl) (h.get 68 ⟨.ge, 41, 309⟩ rfl) (h.get 69 ⟨.le, 41, 310⟩ rfl) (h.get 70 ⟨.ge, 42, 309⟩ rfl) (h.get 71 ⟨.le, 42, 310⟩ rfl) (h.get 120 ⟨.ge, 67, 309⟩ rfl) (h.get 121 ⟨.le, 67, 310⟩ rfl) (h.get 122 ⟨.ge, 68, 309⟩ rfl) (h.get 123 ⟨.le, 68, 310⟩ rfl) (h.get 124 ⟨.ge, 69, 309⟩ rfl) (h.get 125 ⟨.le, 69, 310⟩ rfl) (h.get 126 ⟨.ge, 70, 309⟩ rfl) (h.get 127 ⟨.le, 70, 310⟩ rfl) (h.get 128 ⟨.ge, 71, 309⟩ rfl) (h.get 129 ⟨.le, 71, 310⟩ rfl) (h.get 130 ⟨.ge, 72, 309⟩ rfl) (h.get 131 ⟨.le, 72, 310⟩ rfl) (h.get 132 ⟨.ge, 73, 309⟩ rfl) (h.get 133 ⟨.le, 73, 310⟩ rfl) (h.get 134 ⟨.ge, 74, 309⟩ rfl) (h.get 135 ⟨.le, 74, 310⟩ rfl) (h.get 136 ⟨.ge, 75, 309⟩ rfl) (h.get 137 ⟨.le, 75, 310⟩ rfl) (h.get 138 ⟨.ge, 76, 309⟩ rfl) (h.get 139 ⟨.le, 76, 310⟩ rfl) (h.get 140 ⟨.ge, 77, 309⟩ rfl) (h.get 141 ⟨.le, 77, 310⟩ rfl) (h.get 142 ⟨.ge, 78, 309⟩ rfl) (h.get 143 ⟨.le, 78, 310⟩ rfl) (by norm_num)

theorem core18 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u72 u73 u74 u75 u76 u77 u78 u79 u80 u81 u82 u83 x91 x278 x279 x280 x281 x282 x283 x284 x285 x286 x287 x288 x289 x290 x291 x292 x293 x294 x295 x296 x297 x298 x299 x300 x301 x302 x303 x304 x305 x306 x307 x308 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex278 : x278 = (u0 * u72))
    (ex279 : x279 = (u6 * u78))
    (ex280 : x280 = (x278 + x279))
    (ex281 : x281 = (x91 + x280))
    (ex282 : x282 = (u1 * u73))
    (ex283 : x283 = (u7 * u79))
    (ex284 : x284 = (x282 + x283))
    (ex285 : x285 = (x91 + x284))
    (ex286 : x286 = (u2 * u74))
    (ex287 : x287 = (u8 * u80))
    (ex288 : x288 = (x286 + x287))
    (ex289 : x289 = (x91 + x288))
    (ex290 : x290 = (u3 * u75))
    (ex291 : x291 = (u9 * u81))
    (ex292 : x292 = (x290 + x291))
    (ex293 : x293 = (x91 + x292))
    (ex294 : x294 = (u4 * u76))
    (ex295 : x295 = (u10 * u82))
    (ex296 : x296 = (x294 + x295))
    (ex297 : x297 = (x91 + x296))
    (ex298 : x298 = (u5 * u77))
    (ex299 : x299 = (u11 * u83))
    (ex300 : x300 = (x298 + x299))
    (ex301 : x301 = (x91 + x300))
    (ex302 : x302 = (x281 + x297))
    (ex303 : x303 = (x91 + x289))
    (ex304 : x304 = (x302 + x303))
    (ex305 : x305 = (x285 + x301))
    (ex306 : x306 = (x91 + x293))
    (ex307 : x307 = (x305 + x306))
    (ex308 : x308 = (x304 + x307))
    (ey0 : y0 = (u0 * u72))
    (ey1 : y1 = (u1 * u73))
    (ey2 : y2 = (u2 * u74))
    (ey3 : y3 = (u3 * u75))
    (ey4 : y4 = (u4 * u76))
    (ey5 : y5 = (u5 * u77))
    (ey6 : y6 = (y0 + y1))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (x308 - y10))
    (ey12 : y12 = (u6 * u78))
    (ey13 : y13 = (u7 * u79))
    (ey14 : y14 = (u8 * u80))
    (ey15 : y15 = (u9 * u81))
    (ey16 : y16 = (u10 * u82))
    (ey17 : y17 = (u11 * u83))
    (ey18 : y18 = (y12 + y13))
    (ey19 : y19 = (y14 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (y16 + y20))
    (ey22 : y22 = (y17 + y21))
    : y11 = y22 := by
  have h48 : x280 = u0*u72 + u6*u78 := by linear_combination ex280 + ex278 + ex279
  have h49 : x284 = u1*u73 + u7*u79 := by linear_combination ex284 + ex282 + ex283
  have h50 : x288 = u2*u74 + u8*u80 := by linear_combination ex288 + ex286 + ex287
  have h51 : x292 = u3*u75 + u81*u9 := by linear_combination ex292 + ex290 + ex291
  have h52 : x296 = u10*u82 + u4*u76 := by linear_combination ex296 + ex294 + ex295
  have h53 : x300 = u11*u83 + u5*u77 := by linear_combination ex300 + ex298 + ex299
  have h54 : x281 = u0*u72 + u6*u78 := by linear_combination ex281 + ex91 + h48
  have h55 : x297 = u10*u82 + u4*u76 := by linear_combination ex297 + ex91 + h52
  have h56 : x302 = u0*u72 + u10*u82 + u4*u76 + u6*u78 := by linear_combination ex302 + h54 + h55
  have h57 : x289 = u2*u74 + u8*u80 := by linear_combination ex289 + ex91 + h50
  have h58 : x303 = u2*u74 + u8*u80 := by linear_combination ex303 + ex91 + h57
  have h59 : x304 = u0*u72 + u10*u82 + u2*u74 + u4*u76 + u6*u78 + u8*u80 := by linear_combination ex304 + h56 + h58
  have h60 : x285 = u1*u73 + u7*u79 := by linear_combination ex285 + ex91 + h49
  have h61 : x301 = u11*u83 + u5*u77 := by linear_combination ex301 + ex91 + h53
  have h62 : x305 = u1*u73 + u11*u83 + u5*u77 + u7*u79 := by linear_combination ex305 + h60 + h61
  have h63 : x293 = u3*u75 + u81*u9 := by linear_combination ex293 + ex91 + h51
  have h64 : x306 = u3*u75 + u81*u9 := by linear_combination ex306 + ex91 + h63
  have h65 : x307 = u1*u73 + u11*u83 + u3*u75 + u5*u77 + u7*u79 + u81*u9 := by linear_combination ex307 + h62 + h64
  have h66 : x308 = u0*u72 + u1*u73 + u10*u82 + u11*u83 + u2*u74 + u3*u75 + u4*u76 + u5*u77 + u6*u78 + u7*u79 + u8*u80 + u81*u9 := by linear_combination ex308 + h59 + h65
  have h67 : y6 = u0*u72 + u1*u73 := by linear_combination ey6 + ey0 + ey1
  have h68 : y7 = u0*u72 + u1*u73 + u2*u74 := by linear_combination ey7 + ey2 + h67
  have h69 : y8 = u0*u72 + u1*u73 + u2*u74 + u3*u75 := by linear_combination ey8 + ey3 + h68
  have h70 : y9 = u0*u72 + u1*u73 + u2*u74 + u3*u75 + u4*u76 := by linear_combination ey9 + ey4 + h69
  have h71 : y10 = u0*u72 + u1*u73 + u2*u74 + u3*u75 + u4*u76 + u5*u77 := by linear_combination ey10 + ey5 + h70
  have h72 : y18 = u6*u78 + u7*u79 := by linear_combination ey18 + ey12 + ey13
  have h73 : y19 = u6*u78 + u7*u79 + u8*u80 := by linear_combination ey19 + ey14 + h72
  have h74 : y20 = u6*u78 + u7*u79 + u8*u80 + u81*u9 := by linear_combination ey20 + ey15 + h73
  have h75 : y21 = u10*u82 + u6*u78 + u7*u79 + u8*u80 + u81*u9 := by linear_combination ey21 + ey16 + h74
  have h76 : y11 = u10*u82 + u11*u83 + u6*u78 + u7*u79 + u8*u80 + u81*u9 := by linear_combination ey11 + h66 - h71
  have h77 : y22 = u10*u82 + u11*u83 + u6*u78 + u7*u79 + u8*u80 + u81*u9 := by linear_combination ey22 + ey17 + h75
  have h78 : y11 = y22 := by linear_combination h76 - h77
  exact h78

/-- v0 side balance -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((n 6) - (((u 5) * (u 77)) + (((u 4) * (u 76)) + (((u 3) * (u 75)) + (((u 2) * (u 74)) + (((u 0) * (u 72)) + ((u 1) * (u 73)))))))) = (((u 11) * (u 83)) + (((u 10) * (u 82)) + (((u 9) * (u 81)) + (((u 8) * (u 80)) + (((u 6) * (u 78)) + ((u 7) * (u 79)))))))

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.input wf s u 5 12 rfl rfl), ← (Graph.input wf s u 77 84 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 76 83 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 75 82 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 74 81 rfl rfl), ← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 72 79 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 73 80 rfl rfl), ← (Graph.input wf s u 11 18 rfl rfl), ← (Graph.input wf s u 83 90 rfl rfl), ← (Graph.input wf s u 10 17 rfl rfl), ← (Graph.input wf s u 82 89 rfl rfl), ← (Graph.input wf s u 9 16 rfl rfl), ← (Graph.input wf s u 81 88 rfl rfl), ← (Graph.input wf s u 8 15 rfl rfl), ← (Graph.input wf s u 80 87 rfl rfl), ← (Graph.input wf s u 6 13 rfl rfl), ← (Graph.input wf s u 78 85 rfl rfl), ← (Graph.input wf s u 7 14 rfl rfl), ← (Graph.input wf s u 79 86 rfl rfl)]
  exact core18 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 278) (g.valR s u 279) (g.valR s u 280) (g.valR s u 281) (g.valR s u 282) (g.valR s u 283) (g.valR s u 284) (g.valR s u 285) (g.valR s u 286) (g.valR s u 287) (g.valR s u 288) (g.valR s u 289) (g.valR s u 290) (g.valR s u 291) (g.valR s u 292) (g.valR s u 293) (g.valR s u 294) (g.valR s u 295) (g.valR s u 296) (g.valR s u 297) (g.valR s u 298) (g.valR s u 299) (g.valR s u 300) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 304) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 308) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 187 278 (.bin .mul 7 79) rfl rfl) (Graph.row wf s u 188 279 (.bin .mul 13 85) rfl rfl) (Graph.row wf s u 189 280 (.bin .add 278 279) rfl rfl) (Graph.row wf s u 190 281 (.bin .add 91 280) rfl rfl) (Graph.row wf s u 191 282 (.bin .mul 8 80) rfl rfl) (Graph.row wf s u 192 283 (.bin .mul 14 86) rfl rfl) (Graph.row wf s u 193 284 (.bin .add 282 283) rfl rfl) (Graph.row wf s u 194 285 (.bin .add 91 284) rfl rfl) (Graph.row wf s u 195 286 (.bin .mul 9 81) rfl rfl) (Graph.row wf s u 196 287 (.bin .mul 15 87) rfl rfl) (Graph.row wf s u 197 288 (.bin .add 286 287) rfl rfl) (Graph.row wf s u 198 289 (.bin .add 91 288) rfl rfl) (Graph.row wf s u 199 290 (.bin .mul 10 82) rfl rfl) (Graph.row wf s u 200 291 (.bin .mul 16 88) rfl rfl) (Graph.row wf s u 201 292 (.bin .add 290 291) rfl rfl) (Graph.row wf s u 202 293 (.bin .add 91 292) rfl rfl) (Graph.row wf s u 203 294 (.bin .mul 11 83) rfl rfl) (Graph.row wf s u 204 295 (.bin .mul 17 89) rfl rfl) (Graph.row wf s u 205 296 (.bin .add 294 295) rfl rfl) (Graph.row wf s u 206 297 (.bin .add 91 296) rfl rfl) (Graph.row wf s u 207 298 (.bin .mul 12 84) rfl rfl) (Graph.row wf s u 208 299 (.bin .mul 18 90) rfl rfl) (Graph.row wf s u 209 300 (.bin .add 298 299) rfl rfl) (Graph.row wf s u 210 301 (.bin .add 91 300) rfl rfl) (Graph.row wf s u 211 302 (.bin .add 281 297) rfl rfl) (Graph.row wf s u 212 303 (.bin .add 91 289) rfl rfl) (Graph.row wf s u 213 304 (.bin .add 302 303) rfl rfl) (Graph.row wf s u 214 305 (.bin .add 285 301) rfl rfl) (Graph.row wf s u 215 306 (.bin .add 91 293) rfl rfl) (Graph.row wf s u 216 307 (.bin .add 305 306) rfl rfl) (Graph.row wf s u 217 308 (.bin .add 304 307) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core19 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u72 u73 u74 u75 u76 u77 u78 u79 u80 u81 u82 u83 x91 x278 x279 x280 x281 x282 x283 x284 x285 x286 x287 x288 x289 x290 x291 x292 x293 x294 x295 x296 x297 x298 x299 x300 x301 x302 x303 x304 x305 x306 x307 x308 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex278 : x278 = (u0 * u72))
    (ex279 : x279 = (u6 * u78))
    (ex280 : x280 = (x278 + x279))
    (ex281 : x281 = (x91 + x280))
    (ex282 : x282 = (u1 * u73))
    (ex283 : x283 = (u7 * u79))
    (ex284 : x284 = (x282 + x283))
    (ex285 : x285 = (x91 + x284))
    (ex286 : x286 = (u2 * u74))
    (ex287 : x287 = (u8 * u80))
    (ex288 : x288 = (x286 + x287))
    (ex289 : x289 = (x91 + x288))
    (ex290 : x290 = (u3 * u75))
    (ex291 : x291 = (u9 * u81))
    (ex292 : x292 = (x290 + x291))
    (ex293 : x293 = (x91 + x292))
    (ex294 : x294 = (u4 * u76))
    (ex295 : x295 = (u10 * u82))
    (ex296 : x296 = (x294 + x295))
    (ex297 : x297 = (x91 + x296))
    (ex298 : x298 = (u5 * u77))
    (ex299 : x299 = (u11 * u83))
    (ex300 : x300 = (x298 + x299))
    (ex301 : x301 = (x91 + x300))
    (ex302 : x302 = (x281 + x297))
    (ex303 : x303 = (x91 + x289))
    (ex304 : x304 = (x302 + x303))
    (ex305 : x305 = (x285 + x301))
    (ex306 : x306 = (x91 + x293))
    (ex307 : x307 = (x305 + x306))
    (ex308 : x308 = (x304 + x307))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g144 : x309 ≤ u72 + ((0:ℕ):ℝ)/2^0)
    (g145 : u72 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g146 : x309 ≤ u73 + ((0:ℕ):ℝ)/2^0)
    (g147 : u73 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g148 : x309 ≤ u74 + ((0:ℕ):ℝ)/2^0)
    (g149 : u74 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g150 : x309 ≤ u75 + ((0:ℕ):ℝ)/2^0)
    (g151 : u75 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g152 : x309 ≤ u76 + ((0:ℕ):ℝ)/2^0)
    (g153 : u76 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g154 : x309 ≤ u77 + ((0:ℕ):ℝ)/2^0)
    (g155 : u77 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g156 : x309 ≤ u78 + ((0:ℕ):ℝ)/2^0)
    (g157 : u78 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g158 : x309 ≤ u79 + ((0:ℕ):ℝ)/2^0)
    (g159 : u79 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g160 : x309 ≤ u80 + ((0:ℕ):ℝ)/2^0)
    (g161 : u80 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g162 : x309 ≤ u81 + ((0:ℕ):ℝ)/2^0)
    (g163 : u81 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g164 : x309 ≤ u82 + ((0:ℕ):ℝ)/2^0)
    (g165 : u82 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g166 : x309 ≤ u83 + ((0:ℕ):ℝ)/2^0)
    (g167 : u83 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-192:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x308 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u72 := by linear_combination g144 - ex309
  have bd7 : u72 ≤ (4:ℝ) := by linear_combination g145 + ex310
  have bd8 : |u72| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x278| ≤ (16:ℝ) := by rw [ex278, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u78 := by linear_combination g156 - ex309
  have bd15 : u78 ≤ (4:ℝ) := by linear_combination g157 + ex310
  have bd16 : |u78| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x279| ≤ (16:ℝ) := by rw [ex279, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x280| ≤ (32:ℝ) := by rw [ex280]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x281| ≤ (32:ℝ) := by rw [ex281]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u76 := by linear_combination g152 - ex309
  have bd26 : u76 ≤ (4:ℝ) := by linear_combination g153 + ex310
  have bd27 : |u76| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x294| ≤ (16:ℝ) := by rw [ex294, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u82 := by linear_combination g164 - ex309
  have bd33 : u82 ≤ (4:ℝ) := by linear_combination g165 + ex310
  have bd34 : |u82| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x295| ≤ (16:ℝ) := by rw [ex295, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x296| ≤ (32:ℝ) := by rw [ex296]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x297| ≤ (32:ℝ) := by rw [ex297]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x302| ≤ (64:ℝ) := by rw [ex302]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u74 := by linear_combination g148 - ex309
  have bd44 : u74 ≤ (4:ℝ) := by linear_combination g149 + ex310
  have bd45 : |u74| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x286| ≤ (16:ℝ) := by rw [ex286, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u80 := by linear_combination g160 - ex309
  have bd51 : u80 ≤ (4:ℝ) := by linear_combination g161 + ex310
  have bd52 : |u80| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x287| ≤ (16:ℝ) := by rw [ex287, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x288| ≤ (32:ℝ) := by rw [ex288]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x289| ≤ (32:ℝ) := by rw [ex289]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x303| ≤ (32:ℝ) := by rw [ex303]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x304| ≤ (96:ℝ) := by rw [ex304]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u73 := by linear_combination g146 - ex309
  have bd63 : u73 ≤ (4:ℝ) := by linear_combination g147 + ex310
  have bd64 : |u73| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x282| ≤ (16:ℝ) := by rw [ex282, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u79 := by linear_combination g158 - ex309
  have bd70 : u79 ≤ (4:ℝ) := by linear_combination g159 + ex310
  have bd71 : |u79| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x283| ≤ (16:ℝ) := by rw [ex283, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x284| ≤ (32:ℝ) := by rw [ex284]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x285| ≤ (32:ℝ) := by rw [ex285]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u77 := by linear_combination g154 - ex309
  have bd79 : u77 ≤ (4:ℝ) := by linear_combination g155 + ex310
  have bd80 : |u77| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x298| ≤ (16:ℝ) := by rw [ex298, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u83 := by linear_combination g166 - ex309
  have bd86 : u83 ≤ (4:ℝ) := by linear_combination g167 + ex310
  have bd87 : |u83| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x299| ≤ (16:ℝ) := by rw [ex299, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x300| ≤ (32:ℝ) := by rw [ex300]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x301| ≤ (32:ℝ) := by rw [ex301]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x305| ≤ (64:ℝ) := by rw [ex305]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u75 := by linear_combination g150 - ex309
  have bd96 : u75 ≤ (4:ℝ) := by linear_combination g151 + ex310
  have bd97 : |u75| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x290| ≤ (16:ℝ) := by rw [ex290, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u81 := by linear_combination g162 - ex309
  have bd103 : u81 ≤ (4:ℝ) := by linear_combination g163 + ex310
  have bd104 : |u81| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x291| ≤ (16:ℝ) := by rw [ex291, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x292| ≤ (32:ℝ) := by rw [ex292]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x293| ≤ (32:ℝ) := by rw [ex293]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x306| ≤ (32:ℝ) := by rw [ex306]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x307| ≤ (96:ℝ) := by rw [ex307]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x308| ≤ (192:ℝ) := by rw [ex308]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans (by rw [ey0]; norm_num) (abs_le.mp bd111).1

/-- v0 lower bound -/
def Fact19 (s u n : Nat → ℝ) : Prop := (-192:ℝ) ≤ (n 6)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  exact core19 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 278) (g.valR s u 279) (g.valR s u 280) (g.valR s u 281) (g.valR s u 282) (g.valR s u 283) (g.valR s u 284) (g.valR s u 285) (g.valR s u 286) (g.valR s u 287) (g.valR s u 288) (g.valR s u 289) (g.valR s u 290) (g.valR s u 291) (g.valR s u 292) (g.valR s u 293) (g.valR s u 294) (g.valR s u 295) (g.valR s u 296) (g.valR s u 297) (g.valR s u 298) (g.valR s u 299) (g.valR s u 300) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 304) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 308) (g.valR s u 309) (g.valR s u 310) (-192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 187 278 (.bin .mul 7 79) rfl rfl) (Graph.row wf s u 188 279 (.bin .mul 13 85) rfl rfl) (Graph.row wf s u 189 280 (.bin .add 278 279) rfl rfl) (Graph.row wf s u 190 281 (.bin .add 91 280) rfl rfl) (Graph.row wf s u 191 282 (.bin .mul 8 80) rfl rfl) (Graph.row wf s u 192 283 (.bin .mul 14 86) rfl rfl) (Graph.row wf s u 193 284 (.bin .add 282 283) rfl rfl) (Graph.row wf s u 194 285 (.bin .add 91 284) rfl rfl) (Graph.row wf s u 195 286 (.bin .mul 9 81) rfl rfl) (Graph.row wf s u 196 287 (.bin .mul 15 87) rfl rfl) (Graph.row wf s u 197 288 (.bin .add 286 287) rfl rfl) (Graph.row wf s u 198 289 (.bin .add 91 288) rfl rfl) (Graph.row wf s u 199 290 (.bin .mul 10 82) rfl rfl) (Graph.row wf s u 200 291 (.bin .mul 16 88) rfl rfl) (Graph.row wf s u 201 292 (.bin .add 290 291) rfl rfl) (Graph.row wf s u 202 293 (.bin .add 91 292) rfl rfl) (Graph.row wf s u 203 294 (.bin .mul 11 83) rfl rfl) (Graph.row wf s u 204 295 (.bin .mul 17 89) rfl rfl) (Graph.row wf s u 205 296 (.bin .add 294 295) rfl rfl) (Graph.row wf s u 206 297 (.bin .add 91 296) rfl rfl) (Graph.row wf s u 207 298 (.bin .mul 12 84) rfl rfl) (Graph.row wf s u 208 299 (.bin .mul 18 90) rfl rfl) (Graph.row wf s u 209 300 (.bin .add 298 299) rfl rfl) (Graph.row wf s u 210 301 (.bin .add 91 300) rfl rfl) (Graph.row wf s u 211 302 (.bin .add 281 297) rfl rfl) (Graph.row wf s u 212 303 (.bin .add 91 289) rfl rfl) (Graph.row wf s u 213 304 (.bin .add 302 303) rfl rfl) (Graph.row wf s u 214 305 (.bin .add 285 301) rfl rfl) (Graph.row wf s u 215 306 (.bin .add 91 293) rfl rfl) (Graph.row wf s u 216 307 (.bin .add 305 306) rfl rfl) (Graph.row wf s u 217 308 (.bin .add 304 307) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 144 ⟨.ge, 79, 309⟩ rfl) (h.get 145 ⟨.le, 79, 310⟩ rfl) (h.get 146 ⟨.ge, 80, 309⟩ rfl) (h.get 147 ⟨.le, 80, 310⟩ rfl) (h.get 148 ⟨.ge, 81, 309⟩ rfl) (h.get 149 ⟨.le, 81, 310⟩ rfl) (h.get 150 ⟨.ge, 82, 309⟩ rfl) (h.get 151 ⟨.le, 82, 310⟩ rfl) (h.get 152 ⟨.ge, 83, 309⟩ rfl) (h.get 153 ⟨.le, 83, 310⟩ rfl) (h.get 154 ⟨.ge, 84, 309⟩ rfl) (h.get 155 ⟨.le, 84, 310⟩ rfl) (h.get 156 ⟨.ge, 85, 309⟩ rfl) (h.get 157 ⟨.le, 85, 310⟩ rfl) (h.get 158 ⟨.ge, 86, 309⟩ rfl) (h.get 159 ⟨.le, 86, 310⟩ rfl) (h.get 160 ⟨.ge, 87, 309⟩ rfl) (h.get 161 ⟨.le, 87, 310⟩ rfl) (h.get 162 ⟨.ge, 88, 309⟩ rfl) (h.get 163 ⟨.le, 88, 310⟩ rfl) (h.get 164 ⟨.ge, 89, 309⟩ rfl) (h.get 165 ⟨.le, 89, 310⟩ rfl) (h.get 166 ⟨.ge, 90, 309⟩ rfl) (h.get 167 ⟨.le, 90, 310⟩ rfl) (by norm_num)

theorem core20 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u72 u73 u74 u75 u76 u77 u78 u79 u80 u81 u82 u83 x91 x278 x279 x280 x281 x282 x283 x284 x285 x286 x287 x288 x289 x290 x291 x292 x293 x294 x295 x296 x297 x298 x299 x300 x301 x302 x303 x304 x305 x306 x307 x308 x309 x310 y0 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex278 : x278 = (u0 * u72))
    (ex279 : x279 = (u6 * u78))
    (ex280 : x280 = (x278 + x279))
    (ex281 : x281 = (x91 + x280))
    (ex282 : x282 = (u1 * u73))
    (ex283 : x283 = (u7 * u79))
    (ex284 : x284 = (x282 + x283))
    (ex285 : x285 = (x91 + x284))
    (ex286 : x286 = (u2 * u74))
    (ex287 : x287 = (u8 * u80))
    (ex288 : x288 = (x286 + x287))
    (ex289 : x289 = (x91 + x288))
    (ex290 : x290 = (u3 * u75))
    (ex291 : x291 = (u9 * u81))
    (ex292 : x292 = (x290 + x291))
    (ex293 : x293 = (x91 + x292))
    (ex294 : x294 = (u4 * u76))
    (ex295 : x295 = (u10 * u82))
    (ex296 : x296 = (x294 + x295))
    (ex297 : x297 = (x91 + x296))
    (ex298 : x298 = (u5 * u77))
    (ex299 : x299 = (u11 * u83))
    (ex300 : x300 = (x298 + x299))
    (ex301 : x301 = (x91 + x300))
    (ex302 : x302 = (x281 + x297))
    (ex303 : x303 = (x91 + x289))
    (ex304 : x304 = (x302 + x303))
    (ex305 : x305 = (x285 + x301))
    (ex306 : x306 = (x91 + x293))
    (ex307 : x307 = (x305 + x306))
    (ex308 : x308 = (x304 + x307))
    (ex309 : x309 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex310 : x310 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x309 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g2 : x309 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g4 : x309 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g6 : x309 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g8 : x309 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g10 : x309 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g12 : x309 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g14 : x309 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g16 : x309 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g18 : x309 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g20 : x309 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g22 : x309 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g144 : x309 ≤ u72 + ((0:ℕ):ℝ)/2^0)
    (g145 : u72 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g146 : x309 ≤ u73 + ((0:ℕ):ℝ)/2^0)
    (g147 : u73 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g148 : x309 ≤ u74 + ((0:ℕ):ℝ)/2^0)
    (g149 : u74 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g150 : x309 ≤ u75 + ((0:ℕ):ℝ)/2^0)
    (g151 : u75 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g152 : x309 ≤ u76 + ((0:ℕ):ℝ)/2^0)
    (g153 : u76 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g154 : x309 ≤ u77 + ((0:ℕ):ℝ)/2^0)
    (g155 : u77 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g156 : x309 ≤ u78 + ((0:ℕ):ℝ)/2^0)
    (g157 : u78 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g158 : x309 ≤ u79 + ((0:ℕ):ℝ)/2^0)
    (g159 : u79 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g160 : x309 ≤ u80 + ((0:ℕ):ℝ)/2^0)
    (g161 : u80 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g162 : x309 ≤ u81 + ((0:ℕ):ℝ)/2^0)
    (g163 : u81 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g164 : x309 ≤ u82 + ((0:ℕ):ℝ)/2^0)
    (g165 : u82 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (g166 : x309 ≤ u83 + ((0:ℕ):ℝ)/2^0)
    (g167 : u83 ≤ x310 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((192:ℤ):ℝ)/((1:ℕ):ℝ))
    : x308 ≤ y0 := by
  have bd0 : |x91| ≤ (0:ℝ) := by rw [ex91]; norm_num
  have bd1 : (-4:ℝ) ≤ u0 := by linear_combination g0 - ex309
  have bd2 : u0 ≤ (4:ℝ) := by linear_combination g1 + ex310
  have bd3 : -(4:ℝ) ≤ (-4:ℝ) := by norm_num
  have bd4 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd5 : |u0| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (-4:ℝ) ≤ u72 := by linear_combination g144 - ex309
  have bd7 : u72 ≤ (4:ℝ) := by linear_combination g145 + ex310
  have bd8 : |u72| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd6, bd7.trans bd4⟩
  have bd9 : (4:ℝ) * (4:ℝ) = (16:ℝ) := by norm_num
  have bd10 : |x278| ≤ (16:ℝ) := by rw [ex278, abs_mul]; exact (mul_le_mul bd5 bd8 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd9
  have bd11 : (-4:ℝ) ≤ u6 := by linear_combination g12 - ex309
  have bd12 : u6 ≤ (4:ℝ) := by linear_combination g13 + ex310
  have bd13 : |u6| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd11, bd12.trans bd4⟩
  have bd14 : (-4:ℝ) ≤ u78 := by linear_combination g156 - ex309
  have bd15 : u78 ≤ (4:ℝ) := by linear_combination g157 + ex310
  have bd16 : |u78| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd14, bd15.trans bd4⟩
  have bd17 : |x279| ≤ (16:ℝ) := by rw [ex279, abs_mul]; exact (mul_le_mul bd13 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd9
  have bd18 : (16:ℝ) + (16:ℝ) = (32:ℝ) := by norm_num
  have bd19 : |x280| ≤ (32:ℝ) := by rw [ex280]; exact (abs_add_le _ _).trans ((add_le_add bd10 bd17).trans_eq bd18)
  have bd20 : (0:ℝ) + (32:ℝ) = (32:ℝ) := by norm_num
  have bd21 : |x281| ≤ (32:ℝ) := by rw [ex281]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd19).trans_eq bd20)
  have bd22 : (-4:ℝ) ≤ u4 := by linear_combination g8 - ex309
  have bd23 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex310
  have bd24 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd22, bd23.trans bd4⟩
  have bd25 : (-4:ℝ) ≤ u76 := by linear_combination g152 - ex309
  have bd26 : u76 ≤ (4:ℝ) := by linear_combination g153 + ex310
  have bd27 : |u76| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd25, bd26.trans bd4⟩
  have bd28 : |x294| ≤ (16:ℝ) := by rw [ex294, abs_mul]; exact (mul_le_mul bd24 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd9
  have bd29 : (-4:ℝ) ≤ u10 := by linear_combination g20 - ex309
  have bd30 : u10 ≤ (4:ℝ) := by linear_combination g21 + ex310
  have bd31 : |u10| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd29, bd30.trans bd4⟩
  have bd32 : (-4:ℝ) ≤ u82 := by linear_combination g164 - ex309
  have bd33 : u82 ≤ (4:ℝ) := by linear_combination g165 + ex310
  have bd34 : |u82| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd32, bd33.trans bd4⟩
  have bd35 : |x295| ≤ (16:ℝ) := by rw [ex295, abs_mul]; exact (mul_le_mul bd31 bd34 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd9
  have bd36 : |x296| ≤ (32:ℝ) := by rw [ex296]; exact (abs_add_le _ _).trans ((add_le_add bd28 bd35).trans_eq bd18)
  have bd37 : |x297| ≤ (32:ℝ) := by rw [ex297]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd36).trans_eq bd20)
  have bd38 : (32:ℝ) + (32:ℝ) = (64:ℝ) := by norm_num
  have bd39 : |x302| ≤ (64:ℝ) := by rw [ex302]; exact (abs_add_le _ _).trans ((add_le_add bd21 bd37).trans_eq bd38)
  have bd40 : (-4:ℝ) ≤ u2 := by linear_combination g4 - ex309
  have bd41 : u2 ≤ (4:ℝ) := by linear_combination g5 + ex310
  have bd42 : |u2| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd40, bd41.trans bd4⟩
  have bd43 : (-4:ℝ) ≤ u74 := by linear_combination g148 - ex309
  have bd44 : u74 ≤ (4:ℝ) := by linear_combination g149 + ex310
  have bd45 : |u74| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd43, bd44.trans bd4⟩
  have bd46 : |x286| ≤ (16:ℝ) := by rw [ex286, abs_mul]; exact (mul_le_mul bd42 bd45 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd9
  have bd47 : (-4:ℝ) ≤ u8 := by linear_combination g16 - ex309
  have bd48 : u8 ≤ (4:ℝ) := by linear_combination g17 + ex310
  have bd49 : |u8| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd47, bd48.trans bd4⟩
  have bd50 : (-4:ℝ) ≤ u80 := by linear_combination g160 - ex309
  have bd51 : u80 ≤ (4:ℝ) := by linear_combination g161 + ex310
  have bd52 : |u80| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd50, bd51.trans bd4⟩
  have bd53 : |x287| ≤ (16:ℝ) := by rw [ex287, abs_mul]; exact (mul_le_mul bd49 bd52 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd9
  have bd54 : |x288| ≤ (32:ℝ) := by rw [ex288]; exact (abs_add_le _ _).trans ((add_le_add bd46 bd53).trans_eq bd18)
  have bd55 : |x289| ≤ (32:ℝ) := by rw [ex289]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd54).trans_eq bd20)
  have bd56 : |x303| ≤ (32:ℝ) := by rw [ex303]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd55).trans_eq bd20)
  have bd57 : (64:ℝ) + (32:ℝ) = (96:ℝ) := by norm_num
  have bd58 : |x304| ≤ (96:ℝ) := by rw [ex304]; exact (abs_add_le _ _).trans ((add_le_add bd39 bd56).trans_eq bd57)
  have bd59 : (-4:ℝ) ≤ u1 := by linear_combination g2 - ex309
  have bd60 : u1 ≤ (4:ℝ) := by linear_combination g3 + ex310
  have bd61 : |u1| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd59, bd60.trans bd4⟩
  have bd62 : (-4:ℝ) ≤ u73 := by linear_combination g146 - ex309
  have bd63 : u73 ≤ (4:ℝ) := by linear_combination g147 + ex310
  have bd64 : |u73| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd62, bd63.trans bd4⟩
  have bd65 : |x282| ≤ (16:ℝ) := by rw [ex282, abs_mul]; exact (mul_le_mul bd61 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd61)).trans_eq bd9
  have bd66 : (-4:ℝ) ≤ u7 := by linear_combination g14 - ex309
  have bd67 : u7 ≤ (4:ℝ) := by linear_combination g15 + ex310
  have bd68 : |u7| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd66, bd67.trans bd4⟩
  have bd69 : (-4:ℝ) ≤ u79 := by linear_combination g158 - ex309
  have bd70 : u79 ≤ (4:ℝ) := by linear_combination g159 + ex310
  have bd71 : |u79| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd69, bd70.trans bd4⟩
  have bd72 : |x283| ≤ (16:ℝ) := by rw [ex283, abs_mul]; exact (mul_le_mul bd68 bd71 (abs_nonneg _) ((abs_nonneg _).trans bd68)).trans_eq bd9
  have bd73 : |x284| ≤ (32:ℝ) := by rw [ex284]; exact (abs_add_le _ _).trans ((add_le_add bd65 bd72).trans_eq bd18)
  have bd74 : |x285| ≤ (32:ℝ) := by rw [ex285]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd73).trans_eq bd20)
  have bd75 : (-4:ℝ) ≤ u5 := by linear_combination g10 - ex309
  have bd76 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex310
  have bd77 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd75, bd76.trans bd4⟩
  have bd78 : (-4:ℝ) ≤ u77 := by linear_combination g154 - ex309
  have bd79 : u77 ≤ (4:ℝ) := by linear_combination g155 + ex310
  have bd80 : |u77| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd78, bd79.trans bd4⟩
  have bd81 : |x298| ≤ (16:ℝ) := by rw [ex298, abs_mul]; exact (mul_le_mul bd77 bd80 (abs_nonneg _) ((abs_nonneg _).trans bd77)).trans_eq bd9
  have bd82 : (-4:ℝ) ≤ u11 := by linear_combination g22 - ex309
  have bd83 : u11 ≤ (4:ℝ) := by linear_combination g23 + ex310
  have bd84 : |u11| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd82, bd83.trans bd4⟩
  have bd85 : (-4:ℝ) ≤ u83 := by linear_combination g166 - ex309
  have bd86 : u83 ≤ (4:ℝ) := by linear_combination g167 + ex310
  have bd87 : |u83| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd85, bd86.trans bd4⟩
  have bd88 : |x299| ≤ (16:ℝ) := by rw [ex299, abs_mul]; exact (mul_le_mul bd84 bd87 (abs_nonneg _) ((abs_nonneg _).trans bd84)).trans_eq bd9
  have bd89 : |x300| ≤ (32:ℝ) := by rw [ex300]; exact (abs_add_le _ _).trans ((add_le_add bd81 bd88).trans_eq bd18)
  have bd90 : |x301| ≤ (32:ℝ) := by rw [ex301]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd89).trans_eq bd20)
  have bd91 : |x305| ≤ (64:ℝ) := by rw [ex305]; exact (abs_add_le _ _).trans ((add_le_add bd74 bd90).trans_eq bd38)
  have bd92 : (-4:ℝ) ≤ u3 := by linear_combination g6 - ex309
  have bd93 : u3 ≤ (4:ℝ) := by linear_combination g7 + ex310
  have bd94 : |u3| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd92, bd93.trans bd4⟩
  have bd95 : (-4:ℝ) ≤ u75 := by linear_combination g150 - ex309
  have bd96 : u75 ≤ (4:ℝ) := by linear_combination g151 + ex310
  have bd97 : |u75| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd95, bd96.trans bd4⟩
  have bd98 : |x290| ≤ (16:ℝ) := by rw [ex290, abs_mul]; exact (mul_le_mul bd94 bd97 (abs_nonneg _) ((abs_nonneg _).trans bd94)).trans_eq bd9
  have bd99 : (-4:ℝ) ≤ u9 := by linear_combination g18 - ex309
  have bd100 : u9 ≤ (4:ℝ) := by linear_combination g19 + ex310
  have bd101 : |u9| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd99, bd100.trans bd4⟩
  have bd102 : (-4:ℝ) ≤ u81 := by linear_combination g162 - ex309
  have bd103 : u81 ≤ (4:ℝ) := by linear_combination g163 + ex310
  have bd104 : |u81| ≤ (4:ℝ) := abs_le.mpr ⟨bd3.trans bd102, bd103.trans bd4⟩
  have bd105 : |x291| ≤ (16:ℝ) := by rw [ex291, abs_mul]; exact (mul_le_mul bd101 bd104 (abs_nonneg _) ((abs_nonneg _).trans bd101)).trans_eq bd9
  have bd106 : |x292| ≤ (32:ℝ) := by rw [ex292]; exact (abs_add_le _ _).trans ((add_le_add bd98 bd105).trans_eq bd18)
  have bd107 : |x293| ≤ (32:ℝ) := by rw [ex293]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd106).trans_eq bd20)
  have bd108 : |x306| ≤ (32:ℝ) := by rw [ex306]; exact (abs_add_le _ _).trans ((add_le_add bd0 bd107).trans_eq bd20)
  have bd109 : |x307| ≤ (96:ℝ) := by rw [ex307]; exact (abs_add_le _ _).trans ((add_le_add bd91 bd108).trans_eq bd57)
  have bd110 : (96:ℝ) + (96:ℝ) = (192:ℝ) := by norm_num
  have bd111 : |x308| ≤ (192:ℝ) := by rw [ex308]; exact (abs_add_le _ _).trans ((add_le_add bd58 bd109).trans_eq bd110)
  exact le_trans ((le_abs_self _).trans bd111) (by rw [ey0]; norm_num)

/-- v0 upper bound -/
def Fact20 (s u n : Nat → ℝ) : Prop := (n 6) ≤ (192:ℝ)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  exact core20 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 278) (g.valR s u 279) (g.valR s u 280) (g.valR s u 281) (g.valR s u 282) (g.valR s u 283) (g.valR s u 284) (g.valR s u 285) (g.valR s u 286) (g.valR s u 287) (g.valR s u 288) (g.valR s u 289) (g.valR s u 290) (g.valR s u 291) (g.valR s u 292) (g.valR s u 293) (g.valR s u 294) (g.valR s u 295) (g.valR s u 296) (g.valR s u 297) (g.valR s u 298) (g.valR s u 299) (g.valR s u 300) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 304) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 308) (g.valR s u 309) (g.valR s u 310) (192:ℝ) (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 187 278 (.bin .mul 7 79) rfl rfl) (Graph.row wf s u 188 279 (.bin .mul 13 85) rfl rfl) (Graph.row wf s u 189 280 (.bin .add 278 279) rfl rfl) (Graph.row wf s u 190 281 (.bin .add 91 280) rfl rfl) (Graph.row wf s u 191 282 (.bin .mul 8 80) rfl rfl) (Graph.row wf s u 192 283 (.bin .mul 14 86) rfl rfl) (Graph.row wf s u 193 284 (.bin .add 282 283) rfl rfl) (Graph.row wf s u 194 285 (.bin .add 91 284) rfl rfl) (Graph.row wf s u 195 286 (.bin .mul 9 81) rfl rfl) (Graph.row wf s u 196 287 (.bin .mul 15 87) rfl rfl) (Graph.row wf s u 197 288 (.bin .add 286 287) rfl rfl) (Graph.row wf s u 198 289 (.bin .add 91 288) rfl rfl) (Graph.row wf s u 199 290 (.bin .mul 10 82) rfl rfl) (Graph.row wf s u 200 291 (.bin .mul 16 88) rfl rfl) (Graph.row wf s u 201 292 (.bin .add 290 291) rfl rfl) (Graph.row wf s u 202 293 (.bin .add 91 292) rfl rfl) (Graph.row wf s u 203 294 (.bin .mul 11 83) rfl rfl) (Graph.row wf s u 204 295 (.bin .mul 17 89) rfl rfl) (Graph.row wf s u 205 296 (.bin .add 294 295) rfl rfl) (Graph.row wf s u 206 297 (.bin .add 91 296) rfl rfl) (Graph.row wf s u 207 298 (.bin .mul 12 84) rfl rfl) (Graph.row wf s u 208 299 (.bin .mul 18 90) rfl rfl) (Graph.row wf s u 209 300 (.bin .add 298 299) rfl rfl) (Graph.row wf s u 210 301 (.bin .add 91 300) rfl rfl) (Graph.row wf s u 211 302 (.bin .add 281 297) rfl rfl) (Graph.row wf s u 212 303 (.bin .add 91 289) rfl rfl) (Graph.row wf s u 213 304 (.bin .add 302 303) rfl rfl) (Graph.row wf s u 214 305 (.bin .add 285 301) rfl rfl) (Graph.row wf s u 215 306 (.bin .add 91 293) rfl rfl) (Graph.row wf s u 216 307 (.bin .add 305 306) rfl rfl) (Graph.row wf s u 217 308 (.bin .add 304 307) rfl rfl) (Graph.row wf s u 218 309 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 219 310 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 7, 309⟩ rfl) (h.get 1 ⟨.le, 7, 310⟩ rfl) (h.get 2 ⟨.ge, 8, 309⟩ rfl) (h.get 3 ⟨.le, 8, 310⟩ rfl) (h.get 4 ⟨.ge, 9, 309⟩ rfl) (h.get 5 ⟨.le, 9, 310⟩ rfl) (h.get 6 ⟨.ge, 10, 309⟩ rfl) (h.get 7 ⟨.le, 10, 310⟩ rfl) (h.get 8 ⟨.ge, 11, 309⟩ rfl) (h.get 9 ⟨.le, 11, 310⟩ rfl) (h.get 10 ⟨.ge, 12, 309⟩ rfl) (h.get 11 ⟨.le, 12, 310⟩ rfl) (h.get 12 ⟨.ge, 13, 309⟩ rfl) (h.get 13 ⟨.le, 13, 310⟩ rfl) (h.get 14 ⟨.ge, 14, 309⟩ rfl) (h.get 15 ⟨.le, 14, 310⟩ rfl) (h.get 16 ⟨.ge, 15, 309⟩ rfl) (h.get 17 ⟨.le, 15, 310⟩ rfl) (h.get 18 ⟨.ge, 16, 309⟩ rfl) (h.get 19 ⟨.le, 16, 310⟩ rfl) (h.get 20 ⟨.ge, 17, 309⟩ rfl) (h.get 21 ⟨.le, 17, 310⟩ rfl) (h.get 22 ⟨.ge, 18, 309⟩ rfl) (h.get 23 ⟨.le, 18, 310⟩ rfl) (h.get 144 ⟨.ge, 79, 309⟩ rfl) (h.get 145 ⟨.le, 79, 310⟩ rfl) (h.get 146 ⟨.ge, 80, 309⟩ rfl) (h.get 147 ⟨.le, 80, 310⟩ rfl) (h.get 148 ⟨.ge, 81, 309⟩ rfl) (h.get 149 ⟨.le, 81, 310⟩ rfl) (h.get 150 ⟨.ge, 82, 309⟩ rfl) (h.get 151 ⟨.le, 82, 310⟩ rfl) (h.get 152 ⟨.ge, 83, 309⟩ rfl) (h.get 153 ⟨.le, 83, 310⟩ rfl) (h.get 154 ⟨.ge, 84, 309⟩ rfl) (h.get 155 ⟨.le, 84, 310⟩ rfl) (h.get 156 ⟨.ge, 85, 309⟩ rfl) (h.get 157 ⟨.le, 85, 310⟩ rfl) (h.get 158 ⟨.ge, 86, 309⟩ rfl) (h.get 159 ⟨.le, 86, 310⟩ rfl) (h.get 160 ⟨.ge, 87, 309⟩ rfl) (h.get 161 ⟨.le, 87, 310⟩ rfl) (h.get 162 ⟨.ge, 88, 309⟩ rfl) (h.get 163 ⟨.le, 88, 310⟩ rfl) (h.get 164 ⟨.ge, 89, 309⟩ rfl) (h.get 165 ⟨.le, 89, 310⟩ rfl) (h.get 166 ⟨.ge, 90, 309⟩ rfl) (h.get 167 ⟨.le, 90, 310⟩ rfl) (by norm_num)

theorem core21 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u48 u49 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71 x91 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 x144 x145 x146 x147 x148 x149 x150 x151 x152 x153 x154 x155 x156 x157 x158 x159 x160 x161 x162 x163 x164 x165 x166 x167 x168 x169 x170 x171 x172 x173 x174 x175 x176 x177 x178 x179 x180 x181 x182 x183 x184 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 : ℝ)
    (ex91 : x91 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex123 : x123 = (u0 * u48))
    (ex124 : x124 = (u6 * u54))
    (ex125 : x125 = (x123 + x124))
    (ex126 : x126 = (x91 + x125))
    (ex127 : x127 = (u1 * u49))
    (ex128 : x128 = (u7 * u55))
    (ex129 : x129 = (x127 + x128))
    (ex130 : x130 = (x91 + x129))
    (ex131 : x131 = (u2 * u50))
    (ex132 : x132 = (u8 * u56))
    (ex133 : x133 = (x131 + x132))
    (ex134 : x134 = (x91 + x133))
    (ex135 : x135 = (u3 * u51))
    (ex136 : x136 = (u9 * u57))
    (ex137 : x137 = (x135 + x136))
    (ex138 : x138 = (x91 + x137))
    (ex139 : x139 = (u4 * u52))
    (ex140 : x140 = (u10 * u58))
    (ex141 : x141 = (x139 + x140))
    (ex142 : x142 = (x91 + x141))
    (ex143 : x143 = (u5 * u53))
    (ex144 : x144 = (u11 * u59))
    (ex145 : x145 = (x143 + x144))
    (ex146 : x146 = (x91 + x145))
    (ex147 : x147 = (x126 + x142))
    (ex148 : x148 = (x91 + x134))
    (ex149 : x149 = (x147 + x148))
    (ex150 : x150 = (x130 + x146))
    (ex151 : x151 = (x91 + x138))
    (ex152 : x152 = (x150 + x151))
    (ex153 : x153 = (x149 + x152))
    (ex154 : x154 = (u0 * u60))
    (ex155 : x155 = (u6 * u66))
    (ex156 : x156 = (x154 + x155))
    (ex157 : x157 = (x91 + x156))
    (ex158 : x158 = (u1 * u61))
    (ex159 : x159 = (u7 * u67))
    (ex160 : x160 = (x158 + x159))
    (ex161 : x161 = (x91 + x160))
    (ex162 : x162 = (u2 * u62))
    (ex163 : x163 = (u8 * u68))
    (ex164 : x164 = (x162 + x163))
    (ex165 : x165 = (x91 + x164))
    (ex166 : x166 = (u3 * u63))
    (ex167 : x167 = (u9 * u69))
    (ex168 : x168 = (x166 + x167))
    (ex169 : x169 = (x91 + x168))
    (ex170 : x170 = (u4 * u64))
    (ex171 : x171 = (u10 * u70))
    (ex172 : x172 = (x170 + x171))
    (ex173 : x173 = (x91 + x172))
    (ex174 : x174 = (u5 * u65))
    (ex175 : x175 = (u11 * u71))
    (ex176 : x176 = (x174 + x175))
    (ex177 : x177 = (x91 + x176))
    (ex178 : x178 = (x157 + x173))
    (ex179 : x179 = (x91 + x165))
    (ex180 : x180 = (x178 + x179))
    (ex181 : x181 = (x161 + x177))
    (ex182 : x182 = (x91 + x169))
    (ex183 : x183 = (x181 + x182))
    (ex184 : x184 = (x180 + x183))
    (ey0 : y0 = (x153 - x184))
    (ey1 : y1 = (u48 - u60))
    (ey2 : y2 = (u49 - u61))
    (ey3 : y3 = (u50 - u62))
    (ey4 : y4 = (u51 - u63))
    (ey5 : y5 = (u52 - u64))
    (ey6 : y6 = (u53 - u65))
    (ey7 : y7 = (u54 - u66))
    (ey8 : y8 = (u55 - u67))
    (ey9 : y9 = (u56 - u68))
    (ey10 : y10 = (u57 - u69))
    (ey11 : y11 = (u58 - u70))
    (ey12 : y12 = (u59 - u71))
    (ey13 : y13 = (u0 * y1))
    (ey14 : y14 = (u1 * y2))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (u2 * y3))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (u3 * y4))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (u4 * y5))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (u5 * y6))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u6 * y7))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (u7 * y8))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (u8 * y9))
    (ey29 : y29 = (y27 + y28))
    (ey30 : y30 = (u9 * y10))
    (ey31 : y31 = (y29 + y30))
    (ey32 : y32 = (u10 * y11))
    (ey33 : y33 = (y31 + y32))
    (ey34 : y34 = (u11 * y12))
    (ey35 : y35 = (y33 + y34))
    : y0 = y35 := by
  have h72 : x125 = u0*u48 + u54*u6 := by linear_combination ex125 + ex123 + ex124
  have h73 : x129 = u1*u49 + u55*u7 := by linear_combination ex129 + ex127 + ex128
  have h74 : x133 = u2*u50 + u56*u8 := by linear_combination ex133 + ex131 + ex132
  have h75 : x137 = u3*u51 + u57*u9 := by linear_combination ex137 + ex135 + ex136
  have h76 : x141 = u10*u58 + u4*u52 := by linear_combination ex141 + ex139 + ex140
  have h77 : x145 = u11*u59 + u5*u53 := by linear_combination ex145 + ex143 + ex144
  have h78 : x126 = u0*u48 + u54*u6 := by linear_combination ex126 + ex91 + h72
  have h79 : x142 = u10*u58 + u4*u52 := by linear_combination ex142 + ex91 + h76
  have h80 : x147 = u0*u48 + u10*u58 + u4*u52 + u54*u6 := by linear_combination ex147 + h78 + h79
  have h81 : x134 = u2*u50 + u56*u8 := by linear_combination ex134 + ex91 + h74
  have h82 : x148 = u2*u50 + u56*u8 := by linear_combination ex148 + ex91 + h81
  have h83 : x149 = u0*u48 + u10*u58 + u2*u50 + u4*u52 + u54*u6 + u56*u8 := by linear_combination ex149 + h80 + h82
  have h84 : x130 = u1*u49 + u55*u7 := by linear_combination ex130 + ex91 + h73
  have h85 : x146 = u11*u59 + u5*u53 := by linear_combination ex146 + ex91 + h77
  have h86 : x150 = u1*u49 + u11*u59 + u5*u53 + u55*u7 := by linear_combination ex150 + h84 + h85
  have h87 : x138 = u3*u51 + u57*u9 := by linear_combination ex138 + ex91 + h75
  have h88 : x151 = u3*u51 + u57*u9 := by linear_combination ex151 + ex91 + h87
  have h89 : x152 = u1*u49 + u11*u59 + u3*u51 + u5*u53 + u55*u7 + u57*u9 := by linear_combination ex152 + h86 + h88
  have h90 : x153 = u0*u48 + u1*u49 + u10*u58 + u11*u59 + u2*u50 + u3*u51 + u4*u52 + u5*u53 + u54*u6 + u55*u7 + u56*u8 + u57*u9 := by linear_combination ex153 + h83 + h89
  have h91 : x156 = u0*u60 + u6*u66 := by linear_combination ex156 + ex154 + ex155
  have h92 : x160 = u1*u61 + u67*u7 := by linear_combination ex160 + ex158 + ex159
  have h93 : x164 = u2*u62 + u68*u8 := by linear_combination ex164 + ex162 + ex163
  have h94 : x168 = u3*u63 + u69*u9 := by linear_combination ex168 + ex166 + ex167
  have h95 : x172 = u10*u70 + u4*u64 := by linear_combination ex172 + ex170 + ex171
  have h96 : x176 = u11*u71 + u5*u65 := by linear_combination ex176 + ex174 + ex175
  have h97 : x157 = u0*u60 + u6*u66 := by linear_combination ex157 + ex91 + h91
  have h98 : x173 = u10*u70 + u4*u64 := by linear_combination ex173 + ex91 + h95
  have h99 : x178 = u0*u60 + u10*u70 + u4*u64 + u6*u66 := by linear_combination ex178 + h97 + h98
  have h100 : x165 = u2*u62 + u68*u8 := by linear_combination ex165 + ex91 + h93
  have h101 : x179 = u2*u62 + u68*u8 := by linear_combination ex179 + ex91 + h100
  have h102 : x180 = u0*u60 + u10*u70 + u2*u62 + u4*u64 + u6*u66 + u68*u8 := by linear_combination ex180 + h99 + h101
  have h103 : x161 = u1*u61 + u67*u7 := by linear_combination ex161 + ex91 + h92
  have h104 : x177 = u11*u71 + u5*u65 := by linear_combination ex177 + ex91 + h96
  have h105 : x181 = u1*u61 + u11*u71 + u5*u65 + u67*u7 := by linear_combination ex181 + h103 + h104
  have h106 : x169 = u3*u63 + u69*u9 := by linear_combination ex169 + ex91 + h94
  have h107 : x182 = u3*u63 + u69*u9 := by linear_combination ex182 + ex91 + h106
  have h108 : x183 = u1*u61 + u11*u71 + u3*u63 + u5*u65 + u67*u7 + u69*u9 := by linear_combination ex183 + h105 + h107
  have h109 : x184 = u0*u60 + u1*u61 + u10*u70 + u11*u71 + u2*u62 + u3*u63 + u4*u64 + u5*u65 + u6*u66 + u67*u7 + u68*u8 + u69*u9 := by linear_combination ex184 + h102 + h108
  have h110 : y13 = u0*u48 - u0*u60 := by linear_combination ey13 + (u0)*ey1
  have h111 : y14 = u1*u49 - u1*u61 := by linear_combination ey14 + (u1)*ey2
  have h112 : y15 = u0*u48 - u0*u60 + u1*u49 - u1*u61 := by linear_combination ey15 + h110 + h111
  have h113 : y16 = u2*u50 - u2*u62 := by linear_combination ey16 + (u2)*ey3
  have h114 : y17 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 := by linear_combination ey17 + h112 + h113
  have h115 : y18 = u3*u51 - u3*u63 := by linear_combination ey18 + (u3)*ey4
  have h116 : y19 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 + u3*u51 - u3*u63 := by linear_combination ey19 + h114 + h115
  have h117 : y20 = u4*u52 - u4*u64 := by linear_combination ey20 + (u4)*ey5
  have h118 : y21 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 := by linear_combination ey21 + h116 + h117
  have h119 : y22 = u5*u53 - u5*u65 := by linear_combination ey22 + (u5)*ey6
  have h120 : y23 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 := by linear_combination ey23 + h118 + h119
  have h121 : y24 = u54*u6 - u6*u66 := by linear_combination ey24 + (u6)*ey7
  have h122 : y25 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 + u54*u6 - u6*u66 := by linear_combination ey25 + h120 + h121
  have h123 : y26 = u55*u7 - u67*u7 := by linear_combination ey26 + (u7)*ey8
  have h124 : y27 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 + u54*u6 + u55*u7 - u6*u66 - u67*u7 := by linear_combination ey27 + h122 + h123
  have h125 : y28 = u56*u8 - u68*u8 := by linear_combination ey28 + (u8)*ey9
  have h126 : y29 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 + u54*u6 + u55*u7 + u56*u8 - u6*u66 - u67*u7 - u68*u8 := by linear_combination ey29 + h124 + h125
  have h127 : y30 = u57*u9 - u69*u9 := by linear_combination ey30 + (u9)*ey10
  have h128 : y31 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 + u54*u6 + u55*u7 + u56*u8 + u57*u9 - u6*u66 - u67*u7 - u68*u8 - u69*u9 := by linear_combination ey31 + h126 + h127
  have h129 : y32 = u10*u58 - u10*u70 := by linear_combination ey32 + (u10)*ey11
  have h130 : y33 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u10*u58 - u10*u70 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 + u54*u6 + u55*u7 + u56*u8 + u57*u9 - u6*u66 - u67*u7 - u68*u8 - u69*u9 := by linear_combination ey33 + h128 + h129
  have h131 : y34 = u11*u59 - u11*u71 := by linear_combination ey34 + (u11)*ey12
  have h132 : y0 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u10*u58 - u10*u70 + u11*u59 - u11*u71 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 + u54*u6 + u55*u7 + u56*u8 + u57*u9 - u6*u66 - u67*u7 - u68*u8 - u69*u9 := by linear_combination ey0 + h90 - h109
  have h133 : y35 = u0*u48 - u0*u60 + u1*u49 - u1*u61 + u10*u58 - u10*u70 + u11*u59 - u11*u71 + u2*u50 - u2*u62 + u3*u51 - u3*u63 + u4*u52 - u4*u64 + u5*u53 - u5*u65 + u54*u6 + u55*u7 + u56*u8 + u57*u9 - u6*u66 - u67*u7 - u68*u8 - u69*u9 := by linear_combination ey35 + h130 + h131
  have h134 : y0 = y35 := by linear_combination h132 - h133
  exact h134

/-- normal response to tangent row difference -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((n 1) - (n 2)) = (((((((((((((u 0) * ((u 48) - (u 60))) + ((u 1) * ((u 49) - (u 61)))) + ((u 2) * ((u 50) - (u 62)))) + ((u 3) * ((u 51) - (u 63)))) + ((u 4) * ((u 52) - (u 64)))) + ((u 5) * ((u 53) - (u 65)))) + ((u 6) * ((u 54) - (u 66)))) + ((u 7) * ((u 55) - (u 67)))) + ((u 8) * ((u 56) - (u 68)))) + ((u 9) * ((u 57) - (u 69)))) + ((u 10) * ((u 58) - (u 70)))) + ((u 11) * ((u 59) - (u 71))))

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 48 55 rfl rfl), ← (Graph.input wf s u 60 67 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 49 56 rfl rfl), ← (Graph.input wf s u 61 68 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 50 57 rfl rfl), ← (Graph.input wf s u 62 69 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 51 58 rfl rfl), ← (Graph.input wf s u 63 70 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 52 59 rfl rfl), ← (Graph.input wf s u 64 71 rfl rfl), ← (Graph.input wf s u 5 12 rfl rfl), ← (Graph.input wf s u 53 60 rfl rfl), ← (Graph.input wf s u 65 72 rfl rfl), ← (Graph.input wf s u 6 13 rfl rfl), ← (Graph.input wf s u 54 61 rfl rfl), ← (Graph.input wf s u 66 73 rfl rfl), ← (Graph.input wf s u 7 14 rfl rfl), ← (Graph.input wf s u 55 62 rfl rfl), ← (Graph.input wf s u 67 74 rfl rfl), ← (Graph.input wf s u 8 15 rfl rfl), ← (Graph.input wf s u 56 63 rfl rfl), ← (Graph.input wf s u 68 75 rfl rfl), ← (Graph.input wf s u 9 16 rfl rfl), ← (Graph.input wf s u 57 64 rfl rfl), ← (Graph.input wf s u 69 76 rfl rfl), ← (Graph.input wf s u 10 17 rfl rfl), ← (Graph.input wf s u 58 65 rfl rfl), ← (Graph.input wf s u 70 77 rfl rfl), ← (Graph.input wf s u 11 18 rfl rfl), ← (Graph.input wf s u 59 66 rfl rfl), ← (Graph.input wf s u 71 78 rfl rfl)]
  exact core21 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 91) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 143) (g.valR s u 144) (g.valR s u 145) (g.valR s u 146) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (g.valR s u 153) (g.valR s u 154) (g.valR s u 155) (g.valR s u 156) (g.valR s u 157) (g.valR s u 158) (g.valR s u 159) (g.valR s u 160) (g.valR s u 161) (g.valR s u 162) (g.valR s u 163) (g.valR s u 164) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 168) (g.valR s u 169) (g.valR s u 170) (g.valR s u 171) (g.valR s u 172) (g.valR s u 173) (g.valR s u 174) (g.valR s u 175) (g.valR s u 176) (g.valR s u 177) (g.valR s u 178) (g.valR s u 179) (g.valR s u 180) (g.valR s u 181) (g.valR s u 182) (g.valR s u 183) (g.valR s u 184) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 91 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 32 123 (.bin .mul 7 55) rfl rfl) (Graph.row wf s u 33 124 (.bin .mul 13 61) rfl rfl) (Graph.row wf s u 34 125 (.bin .add 123 124) rfl rfl) (Graph.row wf s u 35 126 (.bin .add 91 125) rfl rfl) (Graph.row wf s u 36 127 (.bin .mul 8 56) rfl rfl) (Graph.row wf s u 37 128 (.bin .mul 14 62) rfl rfl) (Graph.row wf s u 38 129 (.bin .add 127 128) rfl rfl) (Graph.row wf s u 39 130 (.bin .add 91 129) rfl rfl) (Graph.row wf s u 40 131 (.bin .mul 9 57) rfl rfl) (Graph.row wf s u 41 132 (.bin .mul 15 63) rfl rfl) (Graph.row wf s u 42 133 (.bin .add 131 132) rfl rfl) (Graph.row wf s u 43 134 (.bin .add 91 133) rfl rfl) (Graph.row wf s u 44 135 (.bin .mul 10 58) rfl rfl) (Graph.row wf s u 45 136 (.bin .mul 16 64) rfl rfl) (Graph.row wf s u 46 137 (.bin .add 135 136) rfl rfl) (Graph.row wf s u 47 138 (.bin .add 91 137) rfl rfl) (Graph.row wf s u 48 139 (.bin .mul 11 59) rfl rfl) (Graph.row wf s u 49 140 (.bin .mul 17 65) rfl rfl) (Graph.row wf s u 50 141 (.bin .add 139 140) rfl rfl) (Graph.row wf s u 51 142 (.bin .add 91 141) rfl rfl) (Graph.row wf s u 52 143 (.bin .mul 12 60) rfl rfl) (Graph.row wf s u 53 144 (.bin .mul 18 66) rfl rfl) (Graph.row wf s u 54 145 (.bin .add 143 144) rfl rfl) (Graph.row wf s u 55 146 (.bin .add 91 145) rfl rfl) (Graph.row wf s u 56 147 (.bin .add 126 142) rfl rfl) (Graph.row wf s u 57 148 (.bin .add 91 134) rfl rfl) (Graph.row wf s u 58 149 (.bin .add 147 148) rfl rfl) (Graph.row wf s u 59 150 (.bin .add 130 146) rfl rfl) (Graph.row wf s u 60 151 (.bin .add 91 138) rfl rfl) (Graph.row wf s u 61 152 (.bin .add 150 151) rfl rfl) (Graph.row wf s u 62 153 (.bin .add 149 152) rfl rfl) (Graph.row wf s u 63 154 (.bin .mul 7 67) rfl rfl) (Graph.row wf s u 64 155 (.bin .mul 13 73) rfl rfl) (Graph.row wf s u 65 156 (.bin .add 154 155) rfl rfl) (Graph.row wf s u 66 157 (.bin .add 91 156) rfl rfl) (Graph.row wf s u 67 158 (.bin .mul 8 68) rfl rfl) (Graph.row wf s u 68 159 (.bin .mul 14 74) rfl rfl) (Graph.row wf s u 69 160 (.bin .add 158 159) rfl rfl) (Graph.row wf s u 70 161 (.bin .add 91 160) rfl rfl) (Graph.row wf s u 71 162 (.bin .mul 9 69) rfl rfl) (Graph.row wf s u 72 163 (.bin .mul 15 75) rfl rfl) (Graph.row wf s u 73 164 (.bin .add 162 163) rfl rfl) (Graph.row wf s u 74 165 (.bin .add 91 164) rfl rfl) (Graph.row wf s u 75 166 (.bin .mul 10 70) rfl rfl) (Graph.row wf s u 76 167 (.bin .mul 16 76) rfl rfl) (Graph.row wf s u 77 168 (.bin .add 166 167) rfl rfl) (Graph.row wf s u 78 169 (.bin .add 91 168) rfl rfl) (Graph.row wf s u 79 170 (.bin .mul 11 71) rfl rfl) (Graph.row wf s u 80 171 (.bin .mul 17 77) rfl rfl) (Graph.row wf s u 81 172 (.bin .add 170 171) rfl rfl) (Graph.row wf s u 82 173 (.bin .add 91 172) rfl rfl) (Graph.row wf s u 83 174 (.bin .mul 12 72) rfl rfl) (Graph.row wf s u 84 175 (.bin .mul 18 78) rfl rfl) (Graph.row wf s u 85 176 (.bin .add 174 175) rfl rfl) (Graph.row wf s u 86 177 (.bin .add 91 176) rfl rfl) (Graph.row wf s u 87 178 (.bin .add 157 173) rfl rfl) (Graph.row wf s u 88 179 (.bin .add 91 165) rfl rfl) (Graph.row wf s u 89 180 (.bin .add 178 179) rfl rfl) (Graph.row wf s u 90 181 (.bin .add 161 177) rfl rfl) (Graph.row wf s u 91 182 (.bin .add 91 169) rfl rfl) (Graph.row wf s u 92 183 (.bin .add 181 182) rfl rfl) (Graph.row wf s u 93 184 (.bin .add 180 183) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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
    Fact21 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 91 220])
def gStep : StepCert := ⟨100, gPlan, [(0, 589825, 62), (1, 589825, 62), (2, 589825, 62), (3, 589825, 62), (4, 589825, 62), (5, 589825, 62), (6, 589825, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 0, 0), (55, 0, 0), (56, 0, 0), (57, 0, 0), (58, 0, 0), (59, 0, 0), (60, 0, 0), (61, 0, 0), (62, 0, 0), (63, 0, 0), (64, 0, 0), (65, 0, 0), (66, 0, 0), (67, 0, 0), (68, 0, 0), (69, 0, 0), (70, 0, 0), (71, 0, 0), (72, 0, 0), (73, 0, 0), (74, 0, 0), (75, 0, 0), (76, 0, 0), (77, 0, 0), (78, 0, 0), (79, 0, 0), (80, 0, 0), (81, 0, 0), (82, 0, 0), (83, 0, 0), (84, 0, 0), (85, 0, 0), (86, 0, 0), (87, 0, 0), (88, 0, 0), (89, 0, 0), (90, 0, 0), (91, 0, 0), (92, 0, 0), (93, 0, 0), (94, 0, 0), (95, 0, 0), (96, 0, 0), (97, 0, 0), (98, 0, 0), (99, 0, 0), (100, 0, 0), (101, 0, 0), (102, 0, 0), (103, 0, 0), (104, 0, 0), (105, 0, 0), (106, 0, 0), (107, 0, 0), (108, 0, 0), (109, 0, 0), (110, 0, 0), (111, 0, 0), (112, 0, 0), (113, 0, 0), (114, 0, 0), (115, 0, 0), (116, 0, 0), (117, 0, 0), (118, 0, 0), (119, 0, 0), (120, 0, 0), (121, 0, 0), (122, 0, 0), (123, 0, 0), (124, 0, 0), (125, 0, 0), (126, 0, 0), (127, 0, 0), (128, 0, 0), (129, 0, 0), (130, 0, 0), (131, 0, 0), (132, 0, 0), (133, 0, 0), (134, 0, 0), (135, 0, 0), (136, 0, 0), (137, 0, 0), (138, 0, 0), (139, 0, 0), (140, 0, 0), (141, 0, 0), (142, 0, 0), (143, 0, 0), (144, 0, 0), (145, 0, 0), (146, 0, 0), (147, 0, 0), (148, 0, 0), (149, 0, 0), (150, 0, 0), (151, 0, 0), (152, 0, 0), (153, 0, 0), (154, 0, 0), (155, 0, 0), (156, 0, 0), (157, 0, 0), (158, 0, 0), (159, 0, 0), (160, 0, 0), (161, 0, 0), (162, 0, 0), (163, 0, 0), (164, 0, 0), (165, 0, 0), (166, 0, 0), (167, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(589825, 62), (589825, 62), (589825, 62), (589825, 62), (589825, 62), (589825, 62), (589825, 62)], [], 1, [(589825, 62), (589825, 62), (589825, 62), (589825, 62), (589825, 62), (589825, 62), (589825, 62)], []⟩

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
def stepSource : Source := ⟨7, 84, 0, [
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
    .inp 49,
    .inp 50,
    .inp 51,
    .inp 52,
    .inp 53,
    .inp 54,
    .inp 55,
    .inp 56,
    .inp 57,
    .inp 58,
    .inp 59,
    .inp 60,
    .inp 61,
    .inp 62,
    .inp 63,
    .inp 64,
    .inp 65,
    .inp 66,
    .inp 67,
    .inp 68,
    .inp 69,
    .inp 70,
    .inp 71,
    .inp 72,
    .inp 73,
    .inp 74,
    .inp 75,
    .inp 76,
    .inp 77,
    .inp 78,
    .inp 79,
    .inp 80,
    .inp 81,
    .inp 82,
    .inp 83,
    .lit 0x0000000000000000 (0) 1,
    .bin .mul 0 36,
    .bin .mul 6 42,
    .bin .add 85 86,
    .bin .add 84 87,
    .bin .mul 1 37,
    .bin .mul 7 43,
    .bin .add 89 90,
    .bin .add 84 91,
    .bin .mul 2 38,
    .bin .mul 8 44,
    .bin .add 93 94,
    .bin .add 84 95,
    .bin .mul 3 39,
    .bin .mul 9 45,
    .bin .add 97 98,
    .bin .add 84 99,
    .bin .mul 4 40,
    .bin .mul 10 46,
    .bin .add 101 102,
    .bin .add 84 103,
    .bin .mul 5 41,
    .bin .mul 11 47,
    .bin .add 105 106,
    .bin .add 84 107,
    .bin .add 88 104,
    .bin .add 84 96,
    .bin .add 109 110,
    .bin .add 92 108,
    .bin .add 84 100,
    .bin .add 112 113,
    .bin .add 111 114,
    .bin .mul 0 48,
    .bin .mul 6 54,
    .bin .add 116 117,
    .bin .add 84 118,
    .bin .mul 1 49,
    .bin .mul 7 55,
    .bin .add 120 121,
    .bin .add 84 122,
    .bin .mul 2 50,
    .bin .mul 8 56,
    .bin .add 124 125,
    .bin .add 84 126,
    .bin .mul 3 51,
    .bin .mul 9 57,
    .bin .add 128 129,
    .bin .add 84 130,
    .bin .mul 4 52,
    .bin .mul 10 58,
    .bin .add 132 133,
    .bin .add 84 134,
    .bin .mul 5 53,
    .bin .mul 11 59,
    .bin .add 136 137,
    .bin .add 84 138,
    .bin .add 119 135,
    .bin .add 84 127,
    .bin .add 140 141,
    .bin .add 123 139,
    .bin .add 84 131,
    .bin .add 143 144,
    .bin .add 142 145,
    .bin .mul 0 60,
    .bin .mul 6 66,
    .bin .add 147 148,
    .bin .add 84 149,
    .bin .mul 1 61,
    .bin .mul 7 67,
    .bin .add 151 152,
    .bin .add 84 153,
    .bin .mul 2 62,
    .bin .mul 8 68,
    .bin .add 155 156,
    .bin .add 84 157,
    .bin .mul 3 63,
    .bin .mul 9 69,
    .bin .add 159 160,
    .bin .add 84 161,
    .bin .mul 4 64,
    .bin .mul 10 70,
    .bin .add 163 164,
    .bin .add 84 165,
    .bin .mul 5 65,
    .bin .mul 11 71,
    .bin .add 167 168,
    .bin .add 84 169,
    .bin .add 150 166,
    .bin .add 84 158,
    .bin .add 171 172,
    .bin .add 154 170,
    .bin .add 84 162,
    .bin .add 174 175,
    .bin .add 173 176,
    .bin .mul 12 48,
    .bin .mul 18 54,
    .bin .add 178 179,
    .bin .add 84 180,
    .bin .mul 13 49,
    .bin .mul 19 55,
    .bin .add 182 183,
    .bin .add 84 184,
    .bin .mul 14 50,
    .bin .mul 20 56,
    .bin .add 186 187,
    .bin .add 84 188,
    .bin .mul 15 51,
    .bin .mul 21 57,
    .bin .add 190 191,
    .bin .add 84 192,
    .bin .mul 16 52,
    .bin .mul 22 58,
    .bin .add 194 195,
    .bin .add 84 196,
    .bin .mul 17 53,
    .bin .mul 23 59,
    .bin .add 198 199,
    .bin .add 84 200,
    .bin .add 181 197,
    .bin .add 84 189,
    .bin .add 202 203,
    .bin .add 185 201,
    .bin .add 84 193,
    .bin .add 205 206,
    .bin .add 204 207,
    .bin .mul 12 60,
    .bin .mul 18 66,
    .bin .add 209 210,
    .bin .add 84 211,
    .bin .mul 13 61,
    .bin .mul 19 67,
    .bin .add 213 214,
    .bin .add 84 215,
    .bin .mul 14 62,
    .bin .mul 20 68,
    .bin .add 217 218,
    .bin .add 84 219,
    .bin .mul 15 63,
    .bin .mul 21 69,
    .bin .add 221 222,
    .bin .add 84 223,
    .bin .mul 16 64,
    .bin .mul 22 70,
    .bin .add 225 226,
    .bin .add 84 227,
    .bin .mul 17 65,
    .bin .mul 23 71,
    .bin .add 229 230,
    .bin .add 84 231,
    .bin .add 212 228,
    .bin .add 84 220,
    .bin .add 233 234,
    .bin .add 216 232,
    .bin .add 84 224,
    .bin .add 236 237,
    .bin .add 235 238,
    .bin .mul 24 60,
    .bin .mul 30 66,
    .bin .add 240 241,
    .bin .add 84 242,
    .bin .mul 25 61,
    .bin .mul 31 67,
    .bin .add 244 245,
    .bin .add 84 246,
    .bin .mul 26 62,
    .bin .mul 32 68,
    .bin .add 248 249,
    .bin .add 84 250,
    .bin .mul 27 63,
    .bin .mul 33 69,
    .bin .add 252 253,
    .bin .add 84 254,
    .bin .mul 28 64,
    .bin .mul 34 70,
    .bin .add 256 257,
    .bin .add 84 258,
    .bin .mul 29 65,
    .bin .mul 35 71,
    .bin .add 260 261,
    .bin .add 84 262,
    .bin .add 243 259,
    .bin .add 84 251,
    .bin .add 264 265,
    .bin .add 247 263,
    .bin .add 84 255,
    .bin .add 267 268,
    .bin .add 266 269,
    .bin .mul 0 72,
    .bin .mul 6 78,
    .bin .add 271 272,
    .bin .add 84 273,
    .bin .mul 1 73,
    .bin .mul 7 79,
    .bin .add 275 276,
    .bin .add 84 277,
    .bin .mul 2 74,
    .bin .mul 8 80,
    .bin .add 279 280,
    .bin .add 84 281,
    .bin .mul 3 75,
    .bin .mul 9 81,
    .bin .add 283 284,
    .bin .add 84 285,
    .bin .mul 4 76,
    .bin .mul 10 82,
    .bin .add 287 288,
    .bin .add 84 289,
    .bin .mul 5 77,
    .bin .mul 11 83,
    .bin .add 291 292,
    .bin .add 84 293,
    .bin .add 274 290,
    .bin .add 84 282,
    .bin .add 295 296,
    .bin .add 278 294,
    .bin .add 84 286,
    .bin .add 298 299,
    .bin .add 297 300,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1],
  [115, 146, 177, 208, 239, 270, 301], [⟨.ge, 0, 302⟩, ⟨.le, 0, 303⟩, ⟨.ge, 1, 302⟩, ⟨.le, 1, 303⟩, ⟨.ge, 2, 302⟩, ⟨.le, 2, 303⟩, ⟨.ge, 3, 302⟩, ⟨.le, 3, 303⟩, ⟨.ge, 4, 302⟩, ⟨.le, 4, 303⟩, ⟨.ge, 5, 302⟩, ⟨.le, 5, 303⟩, ⟨.ge, 6, 302⟩, ⟨.le, 6, 303⟩, ⟨.ge, 7, 302⟩, ⟨.le, 7, 303⟩, ⟨.ge, 8, 302⟩, ⟨.le, 8, 303⟩, ⟨.ge, 9, 302⟩, ⟨.le, 9, 303⟩, ⟨.ge, 10, 302⟩, ⟨.le, 10, 303⟩, ⟨.ge, 11, 302⟩, ⟨.le, 11, 303⟩, ⟨.ge, 12, 302⟩, ⟨.le, 12, 303⟩, ⟨.ge, 13, 302⟩, ⟨.le, 13, 303⟩, ⟨.ge, 14, 302⟩, ⟨.le, 14, 303⟩, ⟨.ge, 15, 302⟩, ⟨.le, 15, 303⟩, ⟨.ge, 16, 302⟩, ⟨.le, 16, 303⟩, ⟨.ge, 17, 302⟩, ⟨.le, 17, 303⟩, ⟨.ge, 18, 302⟩, ⟨.le, 18, 303⟩, ⟨.ge, 19, 302⟩, ⟨.le, 19, 303⟩, ⟨.ge, 20, 302⟩, ⟨.le, 20, 303⟩, ⟨.ge, 21, 302⟩, ⟨.le, 21, 303⟩, ⟨.ge, 22, 302⟩, ⟨.le, 22, 303⟩, ⟨.ge, 23, 302⟩, ⟨.le, 23, 303⟩, ⟨.ge, 24, 302⟩, ⟨.le, 24, 303⟩, ⟨.ge, 25, 302⟩, ⟨.le, 25, 303⟩, ⟨.ge, 26, 302⟩, ⟨.le, 26, 303⟩, ⟨.ge, 27, 302⟩, ⟨.le, 27, 303⟩, ⟨.ge, 28, 302⟩, ⟨.le, 28, 303⟩, ⟨.ge, 29, 302⟩, ⟨.le, 29, 303⟩, ⟨.ge, 30, 302⟩, ⟨.le, 30, 303⟩, ⟨.ge, 31, 302⟩, ⟨.le, 31, 303⟩, ⟨.ge, 32, 302⟩, ⟨.le, 32, 303⟩, ⟨.ge, 33, 302⟩, ⟨.le, 33, 303⟩, ⟨.ge, 34, 302⟩, ⟨.le, 34, 303⟩, ⟨.ge, 35, 302⟩, ⟨.le, 35, 303⟩, ⟨.ge, 36, 302⟩, ⟨.le, 36, 303⟩, ⟨.ge, 37, 302⟩, ⟨.le, 37, 303⟩, ⟨.ge, 38, 302⟩, ⟨.le, 38, 303⟩, ⟨.ge, 39, 302⟩, ⟨.le, 39, 303⟩, ⟨.ge, 40, 302⟩, ⟨.le, 40, 303⟩, ⟨.ge, 41, 302⟩, ⟨.le, 41, 303⟩, ⟨.ge, 42, 302⟩, ⟨.le, 42, 303⟩, ⟨.ge, 43, 302⟩, ⟨.le, 43, 303⟩, ⟨.ge, 44, 302⟩, ⟨.le, 44, 303⟩, ⟨.ge, 45, 302⟩, ⟨.le, 45, 303⟩, ⟨.ge, 46, 302⟩, ⟨.le, 46, 303⟩, ⟨.ge, 47, 302⟩, ⟨.le, 47, 303⟩, ⟨.ge, 48, 302⟩, ⟨.le, 48, 303⟩, ⟨.ge, 49, 302⟩, ⟨.le, 49, 303⟩, ⟨.ge, 50, 302⟩, ⟨.le, 50, 303⟩, ⟨.ge, 51, 302⟩, ⟨.le, 51, 303⟩, ⟨.ge, 52, 302⟩, ⟨.le, 52, 303⟩, ⟨.ge, 53, 302⟩, ⟨.le, 53, 303⟩, ⟨.ge, 54, 302⟩, ⟨.le, 54, 303⟩, ⟨.ge, 55, 302⟩, ⟨.le, 55, 303⟩, ⟨.ge, 56, 302⟩, ⟨.le, 56, 303⟩, ⟨.ge, 57, 302⟩, ⟨.le, 57, 303⟩, ⟨.ge, 58, 302⟩, ⟨.le, 58, 303⟩, ⟨.ge, 59, 302⟩, ⟨.le, 59, 303⟩, ⟨.ge, 60, 302⟩, ⟨.le, 60, 303⟩, ⟨.ge, 61, 302⟩, ⟨.le, 61, 303⟩, ⟨.ge, 62, 302⟩, ⟨.le, 62, 303⟩, ⟨.ge, 63, 302⟩, ⟨.le, 63, 303⟩, ⟨.ge, 64, 302⟩, ⟨.le, 64, 303⟩, ⟨.ge, 65, 302⟩, ⟨.le, 65, 303⟩, ⟨.ge, 66, 302⟩, ⟨.le, 66, 303⟩, ⟨.ge, 67, 302⟩, ⟨.le, 67, 303⟩, ⟨.ge, 68, 302⟩, ⟨.le, 68, 303⟩, ⟨.ge, 69, 302⟩, ⟨.le, 69, 303⟩, ⟨.ge, 70, 302⟩, ⟨.le, 70, 303⟩, ⟨.ge, 71, 302⟩, ⟨.le, 71, 303⟩, ⟨.ge, 72, 302⟩, ⟨.le, 72, 303⟩, ⟨.ge, 73, 302⟩, ⟨.le, 73, 303⟩, ⟨.ge, 74, 302⟩, ⟨.le, 74, 303⟩, ⟨.ge, 75, 302⟩, ⟨.le, 75, 303⟩, ⟨.ge, 76, 302⟩, ⟨.le, 76, 303⟩, ⟨.ge, 77, 302⟩, ⟨.le, 77, 303⟩, ⟨.ge, 78, 302⟩, ⟨.le, 78, 303⟩, ⟨.ge, 79, 302⟩, ⟨.le, 79, 303⟩, ⟨.ge, 80, 302⟩, ⟨.le, 80, 303⟩, ⟨.ge, 81, 302⟩, ⟨.le, 81, 303⟩, ⟨.ge, 82, 302⟩, ⟨.le, 82, 303⟩, ⟨.ge, 83, 302⟩, ⟨.le, 83, 303⟩]⟩
def stepIds : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
