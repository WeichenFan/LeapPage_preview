import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨40, 7, [
    .bin .mul 40 40,
    .lit 0x3fe4000000000000 (5) 8,
    .lit 0x3fec48c6001f0ac0 (124395540479019) 140737488355328,
    .lit 0x3ff4000000000000 (5) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3fcc71c71c71c71c (2001599834386887) 9007199254740992,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3f50000000000000 (1) 1024,
    .una .rcp 47,
    .bin .mul 41 57,
    .bin .mul 42 57,
    .bin .mul 43 57,
    .bin .add 52 58,
    .una .rcp 61,
    .bin .mul 44 53,
    .bin .mul 62 63,
    .bin .mul 44 54,
    .bin .mul 62 65,
    .bin .add 52 59,
    .una .rcp 67,
    .bin .mul 63 68,
    .bin .add 52 60,
    .una .rcp 70,
    .bin .mul 65 71,
    .bin .mul 44 55,
    .bin .mul 62 73,
    .bin .mul 18 40,
    .bin .mul 19 40,
    .bin .mul 20 40,
    .bin .mul 21 40,
    .bin .mul 22 40,
    .bin .mul 23 40,
    .bin .mul 24 40,
    .bin .mul 25 40,
    .bin .mul 26 40,
    .bin .mul 27 40,
    .bin .mul 28 40,
    .bin .mul 29 40,
    .bin .mul 40 45,
    .bin .sub 30 87,
    .bin .mul 40 88,
    .bin .sub 31 87,
    .bin .mul 40 90,
    .bin .sub 32 87,
    .bin .mul 40 92,
    .bin .sub 33 87,
    .bin .mul 40 94,
    .bin .sub 34 87,
    .bin .mul 40 96,
    .bin .sub 35 87,
    .bin .mul 40 98,
    .bin .sub 0 1,
    .bin .sub 75 76,
    .bin .add 100 101,
    .bin .sub 6 7,
    .bin .sub 81 82,
    .bin .add 103 104,
    .bin .sub 12 13,
    .bin .sub 89 91,
    .bin .add 106 107,
    .bin .mul 102 102,
    .bin .mul 105 105,
    .bin .add 109 110,
    .bin .mul 108 108,
    .bin .add 111 112,
    .bin .sub 113 56,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 114 115,
    .bin .add 56 116,
    .una .sqrt 117,
    .bin .sub 118 48,
    .una .neg 119,
    .bin .mul 64 120,
    .una .rcp 118,
    .bin .mul 121 122,
    .bin .mul 102 123,
    .bin .mul 51 124,
    .una .neg 125,
    .bin .mul 105 123,
    .bin .mul 51 127,
    .una .neg 128,
    .bin .mul 108 123,
    .bin .mul 51 130,
    .una .neg 131,
    .bin .sub 0 3,
    .bin .sub 75 78,
    .bin .add 133 134,
    .bin .sub 6 9,
    .bin .sub 81 84,
    .bin .add 136 137,
    .bin .sub 12 15,
    .bin .sub 89 95,
    .bin .add 139 140,
    .bin .mul 135 135,
    .bin .mul 138 138,
    .bin .add 142 143,
    .bin .mul 141 141,
    .bin .add 144 145,
    .bin .sub 146 56,
    .bin .max 147 115,
    .bin .add 56 148,
    .una .sqrt 149,
    .bin .sub 150 48,
    .una .neg 151,
    .bin .mul 66 152,
    .una .rcp 150,
    .bin .mul 153 154,
    .bin .mul 135 155,
    .bin .mul 51 156,
    .bin .add 125 157,
    .una .neg 157,
    .bin .mul 138 155,
    .bin .mul 51 160,
    .bin .add 128 161,
    .una .neg 161,
    .bin .mul 141 155,
    .bin .mul 51 164,
    .bin .add 131 165,
    .una .neg 165,
    .bin .sub 0 4,
    .bin .sub 75 79,
    .bin .add 168 169,
    .bin .sub 6 10,
    .bin .sub 81 85,
    .bin .add 171 172,
    .bin .sub 12 16,
    .bin .sub 89 97,
    .bin .add 174 175,
    .bin .mul 170 170,
    .bin .mul 173 173,
    .bin .add 177 178,
    .bin .mul 176 176,
    .bin .add 179 180,
    .bin .sub 181 56,
    .bin .max 182 115,
    .bin .add 56 183,
    .una .sqrt 184,
    .bin .sub 185 49,
    .una .neg 186,
    .bin .mul 69 187,
    .una .rcp 185,
    .bin .mul 188 189,
    .bin .mul 170 190,
    .bin .mul 51 191,
    .bin .add 158 192,
    .una .neg 192,
    .bin .mul 173 190,
    .bin .mul 51 195,
    .bin .add 162 196,
    .una .neg 196,
    .bin .mul 176 190,
    .bin .mul 51 199,
    .bin .add 166 200,
    .una .neg 200,
    .bin .sub 1 3,
    .bin .sub 76 78,
    .bin .add 203 204,
    .bin .sub 7 9,
    .bin .sub 82 84,
    .bin .add 206 207,
    .bin .sub 13 15,
    .bin .sub 91 95,
    .bin .add 209 210,
    .bin .mul 205 205,
    .bin .mul 208 208,
    .bin .add 212 213,
    .bin .mul 211 211,
    .bin .add 214 215,
    .bin .sub 216 56,
    .bin .max 217 115,
    .bin .add 56 218,
    .una .sqrt 219,
    .bin .sub 220 49,
    .una .neg 221,
    .bin .mul 69 222,
    .una .rcp 220,
    .bin .mul 223 224,
    .bin .mul 205 225,
    .bin .mul 51 226,
    .bin .add 126 227,
    .bin .sub 159 227,
    .bin .mul 208 225,
    .bin .mul 51 230,
    .bin .add 129 231,
    .bin .sub 163 231,
    .bin .mul 211 225,
    .bin .mul 51 234,
    .bin .add 132 235,
    .bin .sub 167 235,
    .bin .sub 0 2,
    .bin .sub 75 77,
    .bin .add 238 239,
    .bin .sub 6 8,
    .bin .sub 81 83,
    .bin .add 241 242,
    .bin .sub 12 14,
    .bin .sub 89 93,
    .bin .add 244 245,
    .bin .mul 240 240,
    .bin .mul 243 243,
    .bin .add 247 248,
    .bin .mul 246 246,
    .bin .add 249 250,
    .bin .sub 251 56,
    .bin .max 252 115,
    .bin .add 56 253,
    .una .sqrt 254,
    .bin .sub 255 50,
    .una .neg 256,
    .bin .mul 72 257,
    .una .rcp 255,
    .bin .mul 258 259,
    .bin .mul 240 260,
    .bin .mul 51 261,
    .bin .add 193 262,
    .una .neg 262,
    .bin .mul 243 260,
    .bin .mul 51 265,
    .bin .add 197 266,
    .una .neg 266,
    .bin .mul 246 260,
    .bin .mul 51 269,
    .bin .add 201 270,
    .una .neg 270,
    .bin .sub 1 2,
    .bin .sub 76 77,
    .bin .add 273 274,
    .bin .sub 7 8,
    .bin .sub 82 83,
    .bin .add 276 277,
    .bin .sub 13 14,
    .bin .sub 91 93,
    .bin .add 279 280,
    .bin .mul 275 275,
    .bin .mul 278 278,
    .bin .add 282 283,
    .bin .mul 281 281,
    .bin .add 284 285,
    .bin .sub 286 56,
    .bin .max 287 115,
    .bin .add 56 288,
    .una .sqrt 289,
    .bin .sub 290 48,
    .una .neg 291,
    .bin .mul 64 292,
    .una .rcp 290,
    .bin .mul 293 294,
    .bin .mul 275 295,
    .bin .mul 51 296,
    .bin .add 228 297,
    .bin .sub 264 297,
    .bin .mul 278 295,
    .bin .mul 51 300,
    .bin .add 232 301,
    .bin .sub 268 301,
    .bin .mul 281 295,
    .bin .mul 51 304,
    .bin .add 236 305,
    .bin .sub 272 305,
    .bin .sub 1 4,
    .bin .sub 76 79,
    .bin .add 308 309,
    .bin .sub 7 10,
    .bin .sub 82 85,
    .bin .add 311 312,
    .bin .sub 13 16,
    .bin .sub 91 97,
    .bin .add 314 315,
    .bin .mul 310 310,
    .bin .mul 313 313,
    .bin .add 317 318,
    .bin .mul 316 316,
    .bin .add 319 320,
    .bin .sub 321 56,
    .bin .max 322 115,
    .bin .add 56 323,
    .una .sqrt 324,
    .bin .sub 325 48,
    .una .neg 326,
    .bin .mul 74 327,
    .una .rcp 325,
    .bin .mul 328 329,
    .bin .mul 310 330,
    .bin .mul 51 331,
    .bin .add 298 332,
    .bin .sub 194 332,
    .bin .mul 313 330,
    .bin .mul 51 335,
    .bin .add 302 336,
    .bin .sub 198 336,
    .bin .mul 316 330,
    .bin .mul 51 339,
    .bin .add 306 340,
    .bin .sub 202 340,
    .bin .sub 1 5,
    .bin .sub 76 80,
    .bin .add 343 344,
    .bin .sub 7 11,
    .bin .sub 82 86,
    .bin .add 346 347,
    .bin .sub 13 17,
    .bin .sub 91 99,
    .bin .add 349 350,
    .bin .mul 345 345,
    .bin .mul 348 348,
    .bin .add 352 353,
    .bin .mul 351 351,
    .bin .add 354 355,
    .bin .sub 356 56,
    .bin .max 357 115,
    .bin .add 56 358,
    .una .sqrt 359,
    .bin .sub 360 49,
    .una .neg 361,
    .bin .mul 69 362,
    .una .rcp 360,
    .bin .mul 363 364,
    .bin .mul 345 365,
    .bin .mul 51 366,
    .bin .add 333 367,
    .bin .mul 348 365,
    .bin .mul 51 369,
    .bin .add 337 370,
    .bin .mul 351 365,
    .bin .mul 51 372,
    .bin .add 341 373,
    .bin .sub 2 4,
    .bin .sub 77 79,
    .bin .add 375 376,
    .bin .sub 8 10,
    .bin .sub 83 85,
    .bin .add 378 379,
    .bin .sub 14 16,
    .bin .sub 93 97,
    .bin .add 381 382,
    .bin .mul 377 377,
    .bin .mul 380 380,
    .bin .add 384 385,
    .bin .mul 383 383,
    .bin .add 386 387,
    .bin .sub 388 56,
    .bin .max 389 115,
    .bin .add 56 390,
    .una .sqrt 391,
    .bin .sub 392 49,
    .una .neg 393,
    .bin .mul 69 394,
    .una .rcp 392,
    .bin .mul 395 396,
    .bin .mul 377 397,
    .bin .mul 51 398,
    .bin .add 299 399,
    .bin .sub 334 399,
    .bin .mul 380 397,
    .bin .mul 51 402,
    .bin .add 303 403,
    .bin .sub 338 403,
    .bin .mul 383 397,
    .bin .mul 51 406,
    .bin .add 307 407,
    .bin .sub 342 407,
    .bin .sub 2 5,
    .bin .sub 77 80,
    .bin .add 410 411,
    .bin .sub 8 11,
    .bin .sub 83 86,
    .bin .add 413 414,
    .bin .sub 14 17,
    .bin .sub 93 99,
    .bin .add 416 417,
    .bin .mul 412 412,
    .bin .mul 415 415,
    .bin .add 419 420,
    .bin .mul 418 418,
    .bin .add 421 422,
    .bin .sub 423 56,
    .bin .max 424 115,
    .bin .add 56 425,
    .una .sqrt 426,
    .bin .sub 427 48,
    .una .neg 428,
    .bin .mul 66 429,
    .una .rcp 427,
    .bin .mul 430 431,
    .bin .mul 412 432,
    .bin .mul 51 433,
    .bin .add 400 434,
    .bin .mul 415 432,
    .bin .mul 51 436,
    .bin .add 404 437,
    .bin .mul 418 432,
    .bin .mul 51 439,
    .bin .add 408 440,
    .bin .sub 3 4,
    .bin .sub 78 79,
    .bin .add 442 443,
    .bin .sub 9 10,
    .bin .sub 84 85,
    .bin .add 445 446,
    .bin .sub 15 16,
    .bin .sub 95 97,
    .bin .add 448 449,
    .bin .mul 444 444,
    .bin .mul 447 447,
    .bin .add 451 452,
    .bin .mul 450 450,
    .bin .add 453 454,
    .bin .sub 455 56,
    .bin .max 456 115,
    .bin .add 56 457,
    .una .sqrt 458,
    .bin .sub 459 48,
    .una .neg 460,
    .bin .mul 64 461,
    .una .rcp 459,
    .bin .mul 462 463,
    .bin .mul 444 464,
    .bin .mul 51 465,
    .bin .add 229 466,
    .bin .sub 401 466,
    .bin .mul 447 464,
    .bin .mul 51 469,
    .bin .add 233 470,
    .bin .sub 405 470,
    .bin .mul 450 464,
    .bin .mul 51 473,
    .bin .add 237 474,
    .bin .sub 409 474,
    .bin .sub 3 5,
    .bin .sub 78 80,
    .bin .add 477 478,
    .bin .sub 9 11,
    .bin .sub 84 86,
    .bin .add 480 481,
    .bin .sub 15 17,
    .bin .sub 95 99,
    .bin .add 483 484,
    .bin .mul 479 479,
    .bin .mul 482 482,
    .bin .add 486 487,
    .bin .mul 485 485,
    .bin .add 488 489,
    .bin .sub 490 56,
    .bin .max 491 115,
    .bin .add 56 492,
    .una .sqrt 493,
    .bin .sub 494 50,
    .una .neg 495,
    .bin .mul 72 496,
    .una .rcp 494,
    .bin .mul 497 498,
    .bin .mul 479 499,
    .bin .mul 51 500,
    .bin .add 467 501,
    .bin .mul 482 499,
    .bin .mul 51 503,
    .bin .add 471 504,
    .bin .mul 485 499,
    .bin .mul 51 506,
    .bin .add 475 507,
    .bin .sub 4 5,
    .bin .sub 79 80,
    .bin .add 509 510,
    .bin .sub 10 11,
    .bin .sub 85 86,
    .bin .add 512 513,
    .bin .sub 16 17,
    .bin .sub 97 99,
    .bin .add 515 516,
    .bin .mul 511 511,
    .bin .mul 514 514,
    .bin .add 518 519,
    .bin .mul 517 517,
    .bin .add 520 521,
    .bin .sub 522 56,
    .bin .max 523 115,
    .bin .add 56 524,
    .una .sqrt 525,
    .bin .sub 526 48,
    .una .neg 527,
    .bin .mul 64 528,
    .una .rcp 526,
    .bin .mul 529 530,
    .bin .mul 511 531,
    .bin .mul 51 532,
    .bin .add 468 533,
    .bin .mul 514 531,
    .bin .mul 51 535,
    .bin .add 472 536,
    .bin .mul 517 531,
    .bin .mul 51 538,
    .bin .add 476 539,
    .bin .add 75 263,
    .bin .add 76 368,
    .bin .add 77 435,
    .bin .add 78 502,
    .bin .add 79 534,
    .bin .add 81 267,
    .bin .add 82 371,
    .bin .add 83 438,
    .bin .add 84 505,
    .bin .add 85 537,
    .bin .add 89 271,
    .bin .add 91 374,
    .bin .add 93 441,
    .bin .add 95 508,
    .bin .add 97 540,
    .bin .sub 541 542,
    .bin .add 100 556,
    .bin .sub 546 547,
    .bin .add 103 558,
    .bin .sub 551 552,
    .bin .add 106 560,
    .bin .mul 557 557,
    .bin .mul 559 559,
    .bin .add 562 563,
    .bin .mul 561 561,
    .bin .add 564 565,
    .bin .sub 566 56,
    .bin .max 567 115,
    .bin .add 56 568,
    .una .sqrt 569,
    .bin .sub 570 48,
    .una .neg 571,
    .bin .mul 58 121,
    .bin .sub 572 573,
    .bin .mul 64 574,
    .una .rcp 570,
    .bin .mul 575 576,
    .bin .mul 557 577,
    .bin .mul 51 578,
    .bin .sub 541 544,
    .bin .add 133 580,
    .bin .sub 546 549,
    .bin .add 136 582,
    .bin .sub 551 554,
    .bin .add 139 584,
    .bin .mul 581 581,
    .bin .mul 583 583,
    .bin .add 586 587,
    .bin .mul 585 585,
    .bin .add 588 589,
    .bin .sub 590 56,
    .bin .max 591 115,
    .bin .add 56 592,
    .una .sqrt 593,
    .bin .sub 594 48,
    .una .neg 595,
    .bin .mul 58 153,
    .bin .sub 596 597,
    .bin .mul 66 598,
    .una .rcp 594,
    .bin .mul 599 600,
    .bin .mul 581 601,
    .bin .mul 51 602,
    .bin .add 579 603,
    .bin .sub 541 545,
    .bin .add 168 605,
    .bin .sub 546 550,
    .bin .add 171 607,
    .bin .sub 551 555,
    .bin .add 174 609,
    .bin .mul 606 606,
    .bin .mul 608 608,
    .bin .add 611 612,
    .bin .mul 610 610,
    .bin .add 613 614,
    .bin .sub 615 56,
    .bin .max 616 115,
    .bin .add 56 617,
    .una .sqrt 618,
    .bin .sub 619 49,
    .una .neg 620,
    .bin .mul 59 188,
    .bin .sub 621 622,
    .bin .mul 69 623,
    .una .rcp 619,
    .bin .mul 624 625,
    .bin .mul 606 626,
    .bin .mul 51 627,
    .bin .add 604 628,
    .bin .sub 541 543,
    .bin .add 238 630,
    .bin .sub 546 548,
    .bin .add 241 632,
    .bin .sub 551 553,
    .bin .add 244 634,
    .bin .mul 631 631,
    .bin .mul 633 633,
    .bin .add 636 637,
    .bin .mul 635 635,
    .bin .add 638 639,
    .bin .sub 640 56,
    .bin .max 641 115,
    .bin .add 56 642,
    .una .sqrt 643,
    .bin .sub 644 50,
    .una .neg 645,
    .bin .mul 60 258,
    .bin .sub 646 647,
    .bin .mul 72 648,
    .una .rcp 644,
    .bin .mul 649 650,
    .bin .mul 631 651,
    .bin .mul 51 652,
    .bin .add 629 653,
    .bin .add 541 654,
    .bin .add 0 655,
    .una .neg 367,
    .una .neg 370,
    .una .neg 373,
    .bin .sub 657 434,
    .bin .sub 658 437,
    .bin .sub 659 440,
    .bin .sub 660 501,
    .bin .sub 661 504,
    .bin .sub 662 507,
    .bin .sub 663 533,
    .bin .sub 664 536,
    .bin .sub 665 539,
    .bin .add 80 666,
    .bin .add 86 667,
    .bin .add 99 668,
    .una .neg 579,
    .bin .sub 542 544,
    .bin .add 203 673,
    .bin .sub 547 549,
    .bin .add 206 675,
    .bin .sub 552 554,
    .bin .add 209 677,
    .bin .mul 674 674,
    .bin .mul 676 676,
    .bin .add 679 680,
    .bin .mul 678 678,
    .bin .add 681 682,
    .bin .sub 683 56,
    .bin .max 684 115,
    .bin .add 56 685,
    .una .sqrt 686,
    .bin .sub 687 49,
    .una .neg 688,
    .bin .mul 59 223,
    .bin .sub 689 690,
    .bin .mul 69 691,
    .una .rcp 687,
    .bin .mul 692 693,
    .bin .mul 674 694,
    .bin .mul 51 695,
    .bin .add 672 696,
    .bin .sub 542 543,
    .bin .add 273 698,
    .bin .sub 547 548,
    .bin .add 276 700,
    .bin .sub 552 553,
    .bin .add 279 702,
    .bin .mul 699 699,
    .bin .mul 701 701,
    .bin .add 704 705,
    .bin .mul 703 703,
    .bin .add 706 707,
    .bin .sub 708 56,
    .bin .max 709 115,
    .bin .add 56 710,
    .una .sqrt 711,
    .bin .sub 712 48,
    .una .neg 713,
    .bin .mul 58 293,
    .bin .sub 714 715,
    .bin .mul 64 716,
    .una .rcp 712,
    .bin .mul 717 718,
    .bin .mul 699 719,
    .bin .mul 51 720,
    .bin .add 697 721,
    .bin .sub 542 545,
    .bin .add 308 723,
    .bin .sub 547 550,
    .bin .add 311 725,
    .bin .sub 552 555,
    .bin .add 314 727,
    .bin .mul 724 724,
    .bin .mul 726 726,
    .bin .add 729 730,
    .bin .mul 728 728,
    .bin .add 731 732,
    .bin .sub 733 56,
    .bin .max 734 115,
    .bin .add 56 735,
    .una .sqrt 736,
    .bin .sub 737 48,
    .una .neg 738,
    .bin .mul 58 328,
    .bin .sub 739 740,
    .bin .mul 74 741,
    .una .rcp 737,
    .bin .mul 742 743,
    .bin .mul 724 744,
    .bin .mul 51 745,
    .bin .add 722 746,
    .bin .sub 542 669,
    .bin .add 343 748,
    .bin .sub 547 670,
    .bin .add 346 750,
    .bin .sub 552 671,
    .bin .add 349 752,
    .bin .mul 749 749,
    .bin .mul 751 751,
    .bin .add 754 755,
    .bin .mul 753 753,
    .bin .add 756 757,
    .bin .sub 758 56,
    .bin .max 759 115,
    .bin .add 56 760,
    .una .sqrt 761,
    .bin .sub 762 49,
    .una .neg 763,
    .bin .mul 59 363,
    .bin .sub 764 765,
    .bin .mul 69 766,
    .una .rcp 762,
    .bin .mul 767 768,
    .bin .mul 749 769,
    .bin .mul 51 770,
    .bin .add 747 771,
    .bin .add 542 772,
    .bin .add 1 773,
    .una .neg 653,
    .bin .sub 775 721,
    .bin .sub 543 545,
    .bin .add 375 777,
    .bin .sub 548 550,
    .bin .add 378 779,
    .bin .sub 553 555,
    .bin .add 381 781,
    .bin .mul 778 778,
    .bin .mul 780 780,
    .bin .add 783 784,
    .bin .mul 782 782,
    .bin .add 785 786,
    .bin .sub 787 56,
    .bin .max 788 115,
    .bin .add 56 789,
    .una .sqrt 790,
    .bin .sub 791 49,
    .una .neg 792,
    .bin .mul 59 395,
    .bin .sub 793 794,
    .bin .mul 69 795,
    .una .rcp 791,
    .bin .mul 796 797,
    .bin .mul 778 798,
    .bin .mul 51 799,
    .bin .add 776 800,
    .bin .sub 543 669,
    .bin .add 410 802,
    .bin .sub 548 670,
    .bin .add 413 804,
    .bin .sub 553 671,
    .bin .add 416 806,
    .bin .mul 803 803,
    .bin .mul 805 805,
    .bin .add 808 809,
    .bin .mul 807 807,
    .bin .add 810 811,
    .bin .sub 812 56,
    .bin .max 813 115,
    .bin .add 56 814,
    .una .sqrt 815,
    .bin .sub 816 48,
    .una .neg 817,
    .bin .mul 58 430,
    .bin .sub 818 819,
    .bin .mul 66 820,
    .una .rcp 816,
    .bin .mul 821 822,
    .bin .mul 803 823,
    .bin .mul 51 824,
    .bin .add 801 825,
    .bin .add 543 826,
    .bin .add 2 827,
    .una .neg 603,
    .bin .sub 829 696,
    .bin .sub 544 545,
    .bin .add 442 831,
    .bin .sub 549 550,
    .bin .add 445 833,
    .bin .sub 554 555,
    .bin .add 448 835,
    .bin .mul 832 832,
    .bin .mul 834 834,
    .bin .add 837 838,
    .bin .mul 836 836,
    .bin .add 839 840,
    .bin .sub 841 56,
    .bin .max 842 115,
    .bin .add 56 843,
    .una .sqrt 844,
    .bin .sub 845 48,
    .una .neg 846,
    .bin .mul 58 462,
    .bin .sub 847 848,
    .bin .mul 64 849,
    .una .rcp 845,
    .bin .mul 850 851,
    .bin .mul 832 852,
    .bin .mul 51 853,
    .bin .add 830 854,
    .bin .sub 544 669,
    .bin .add 477 856,
    .bin .sub 549 670,
    .bin .add 480 858,
    .bin .sub 554 671,
    .bin .add 483 860,
    .bin .mul 857 857,
    .bin .mul 859 859,
    .bin .add 862 863,
    .bin .mul 861 861,
    .bin .add 864 865,
    .bin .sub 866 56,
    .bin .max 867 115,
    .bin .add 56 868,
    .una .sqrt 869,
    .bin .sub 870 50,
    .una .neg 871,
    .bin .mul 60 497,
    .bin .sub 872 873,
    .bin .mul 72 874,
    .una .rcp 870,
    .bin .mul 875 876,
    .bin .mul 857 877,
    .bin .mul 51 878,
    .bin .add 855 879,
    .bin .add 544 880,
    .bin .add 3 881,
    .una .neg 628,
    .bin .sub 883 746,
    .bin .sub 884 800,
    .bin .sub 885 854,
    .bin .sub 545 669,
    .bin .add 509 887,
    .bin .sub 550 670,
    .bin .add 512 889,
    .bin .sub 555 671,
    .bin .add 515 891,
    .bin .mul 888 888,
    .bin .mul 890 890,
    .bin .add 893 894,
    .bin .mul 892 892,
    .bin .add 895 896,
    .bin .sub 897 56,
    .bin .max 898 115,
    .bin .add 56 899,
    .una .sqrt 900,
    .bin .sub 901 48,
    .una .neg 902,
    .bin .mul 58 529,
    .bin .sub 903 904,
    .bin .mul 64 905,
    .una .rcp 901,
    .bin .mul 906 907,
    .bin .mul 888 908,
    .bin .mul 51 909,
    .bin .add 886 910,
    .bin .add 545 911,
    .bin .add 4 912,
    .una .neg 771,
    .bin .sub 914 825,
    .bin .sub 915 879,
    .bin .sub 916 910,
    .bin .add 669 917,
    .bin .add 5 918,
    .bin .mul 559 577,
    .bin .mul 51 920,
    .bin .mul 583 601,
    .bin .mul 51 922,
    .bin .add 921 923,
    .bin .mul 608 626,
    .bin .mul 51 925,
    .bin .add 924 926,
    .bin .mul 633 651,
    .bin .mul 51 928,
    .bin .add 927 929,
    .bin .add 546 930,
    .bin .add 6 931,
    .una .neg 921,
    .bin .mul 676 694,
    .bin .mul 51 934,
    .bin .add 933 935,
    .bin .mul 701 719,
    .bin .mul 51 937,
    .bin .add 936 938,
    .bin .mul 726 744,
    .bin .mul 51 940,
    .bin .add 939 941,
    .bin .mul 751 769,
    .bin .mul 51 943,
    .bin .add 942 944,
    .bin .add 547 945,
    .bin .add 7 946,
    .una .neg 929,
    .bin .sub 948 938,
    .bin .mul 780 798,
    .bin .mul 51 950,
    .bin .add 949 951,
    .bin .mul 805 823,
    .bin .mul 51 953,
    .bin .add 952 954,
    .bin .add 548 955,
    .bin .add 8 956,
    .una .neg 923,
    .bin .sub 958 935,
    .bin .mul 834 852,
    .bin .mul 51 960,
    .bin .add 959 961,
    .bin .mul 859 877,
    .bin .mul 51 963,
    .bin .add 962 964,
    .bin .add 549 965,
    .bin .add 9 966,
    .una .neg 926,
    .bin .sub 968 941,
    .bin .sub 969 951,
    .bin .sub 970 961,
    .bin .mul 890 908,
    .bin .mul 51 972,
    .bin .add 971 973,
    .bin .add 550 974,
    .bin .add 10 975,
    .una .neg 944,
    .bin .sub 977 954,
    .bin .sub 978 964,
    .bin .sub 979 973,
    .bin .add 670 980,
    .bin .add 11 981,
    .bin .mul 561 577,
    .bin .mul 51 983,
    .bin .mul 585 601,
    .bin .mul 51 985,
    .bin .add 984 986,
    .bin .mul 610 626,
    .bin .mul 51 988,
    .bin .add 987 989,
    .bin .mul 635 651,
    .bin .mul 51 991,
    .bin .add 990 992,
    .bin .add 551 993,
    .bin .add 12 994,
    .una .neg 984,
    .bin .mul 678 694,
    .bin .mul 51 997,
    .bin .add 996 998,
    .bin .mul 703 719,
    .bin .mul 51 1000,
    .bin .add 999 1001,
    .bin .mul 728 744,
    .bin .mul 51 1003,
    .bin .add 1002 1004,
    .bin .mul 753 769,
    .bin .mul 51 1006,
    .bin .add 1005 1007,
    .bin .add 552 1008,
    .bin .add 13 1009,
    .una .neg 992,
    .bin .sub 1011 1001,
    .bin .mul 782 798,
    .bin .mul 51 1013,
    .bin .add 1012 1014,
    .bin .mul 807 823,
    .bin .mul 51 1016,
    .bin .add 1015 1017,
    .bin .add 553 1018,
    .bin .add 14 1019,
    .una .neg 986,
    .bin .sub 1021 998,
    .bin .mul 836 852,
    .bin .mul 51 1023,
    .bin .add 1022 1024,
    .bin .mul 861 877,
    .bin .mul 51 1026,
    .bin .add 1025 1027,
    .bin .add 554 1028,
    .bin .add 15 1029,
    .una .neg 989,
    .bin .sub 1031 1004,
    .bin .sub 1032 1014,
    .bin .sub 1033 1024,
    .bin .mul 892 908,
    .bin .mul 51 1035,
    .bin .add 1034 1036,
    .bin .add 555 1037,
    .bin .add 16 1038,
    .una .neg 1007,
    .bin .sub 1040 1017,
    .bin .sub 1041 1027,
    .bin .sub 1042 1036,
    .bin .add 671 1043,
    .bin .add 17 1044,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 1046 46,
    .una .rcp 40,
    .bin .mul 1047 1048,
    .bin .mul 655 1049,
    .bin .mul 773 1049,
    .bin .mul 827 1049,
    .bin .mul 881 1049,
    .bin .mul 912 1049,
    .bin .mul 918 1049,
    .bin .mul 931 1049,
    .bin .mul 946 1049,
    .bin .mul 956 1049,
    .bin .mul 966 1049,
    .bin .mul 975 1049,
    .bin .mul 981 1049,
    .bin .mul 994 1049,
    .bin .mul 1009 1049,
    .bin .mul 1019 1049,
    .bin .mul 1029 1049,
    .bin .mul 1038 1049,
    .bin .mul 1044 1049,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0x4030000000000000 (16) 1],
  [656, 774, 828, 882, 913, 919, 932, 947, 957, 967, 976, 982, 995, 1010, 1020, 1030, 1039, 1045, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 118, 121, 570, 575], [⟨.ge, 0, 1068⟩, ⟨.le, 0, 1069⟩, ⟨.ge, 1, 1068⟩, ⟨.le, 1, 1069⟩, ⟨.ge, 2, 1068⟩, ⟨.le, 2, 1069⟩, ⟨.ge, 3, 1068⟩, ⟨.le, 3, 1069⟩, ⟨.ge, 4, 1068⟩, ⟨.le, 4, 1069⟩, ⟨.ge, 5, 1068⟩, ⟨.le, 5, 1069⟩, ⟨.ge, 6, 1068⟩, ⟨.le, 6, 1069⟩, ⟨.ge, 7, 1068⟩, ⟨.le, 7, 1069⟩, ⟨.ge, 8, 1068⟩, ⟨.le, 8, 1069⟩, ⟨.ge, 9, 1068⟩, ⟨.le, 9, 1069⟩, ⟨.ge, 10, 1068⟩, ⟨.le, 10, 1069⟩, ⟨.ge, 11, 1068⟩, ⟨.le, 11, 1069⟩, ⟨.ge, 12, 1068⟩, ⟨.le, 12, 1069⟩, ⟨.ge, 13, 1068⟩, ⟨.le, 13, 1069⟩, ⟨.ge, 14, 1068⟩, ⟨.le, 14, 1069⟩, ⟨.ge, 15, 1068⟩, ⟨.le, 15, 1069⟩, ⟨.ge, 16, 1068⟩, ⟨.le, 16, 1069⟩, ⟨.ge, 17, 1068⟩, ⟨.le, 17, 1069⟩, ⟨.ge, 18, 1070⟩, ⟨.le, 18, 51⟩, ⟨.ge, 19, 1070⟩, ⟨.le, 19, 51⟩, ⟨.ge, 20, 1070⟩, ⟨.le, 20, 51⟩, ⟨.ge, 21, 1070⟩, ⟨.le, 21, 51⟩, ⟨.ge, 22, 1070⟩, ⟨.le, 22, 51⟩, ⟨.ge, 23, 1070⟩, ⟨.le, 23, 51⟩, ⟨.ge, 24, 1070⟩, ⟨.le, 24, 51⟩, ⟨.ge, 25, 1070⟩, ⟨.le, 25, 51⟩, ⟨.ge, 26, 1070⟩, ⟨.le, 26, 51⟩, ⟨.ge, 27, 1070⟩, ⟨.le, 27, 51⟩, ⟨.ge, 28, 1070⟩, ⟨.le, 28, 51⟩, ⟨.ge, 29, 1070⟩, ⟨.le, 29, 51⟩, ⟨.ge, 30, 1070⟩, ⟨.le, 30, 51⟩, ⟨.ge, 31, 1070⟩, ⟨.le, 31, 51⟩, ⟨.ge, 32, 1070⟩, ⟨.le, 32, 51⟩, ⟨.ge, 33, 1070⟩, ⟨.le, 33, 51⟩, ⟨.ge, 34, 1070⟩, ⟨.le, 34, 51⟩, ⟨.ge, 35, 1070⟩, ⟨.le, 35, 51⟩, ⟨.ge, 40, 1071⟩, ⟨.le, 40, 1072⟩, ⟨.ge, 41, 115⟩, ⟨.le, 41, 1071⟩, ⟨.ge, 42, 115⟩, ⟨.le, 42, 1071⟩, ⟨.ge, 43, 115⟩, ⟨.le, 43, 1071⟩, ⟨.ge, 44, 1073⟩, ⟨.le, 44, 1074⟩, ⟨.ge, 45, 115⟩, ⟨.le, 45, 1075⟩, ⟨.ge, 46, 115⟩, ⟨.le, 46, 1073⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 375, 3420, 111, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 3,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 5 1,
    .madw 7 1 320 5,
    .ldF 3409 7 0,
    .ldF 3408 7 8,
    .ldF 3407 7 16,
    .ldF 3406 7 24,
    .ldF 3405 7 32,
    .ldF 3404 7 40,
    .ldF 3403 7 48,
    .ldF 3402 7 56,
    .ldF 3401 7 64,
    .ldF 3400 7 72,
    .ldF 3399 7 80,
    .ldF 3398 7 88,
    .ldF 3397 7 96,
    .ldF 3396 7 104,
    .ldF 3395 7 112,
    .ldF 3394 7 120,
    .ldF 3393 7 128,
    .ldF 3392 7 136,
    .ldF 3391 7 144,
    .ldF 3390 7 152,
    .ldF 3389 7 160,
    .ldF 3388 7 168,
    .ldF 3387 7 176,
    .ldF 3386 7 184,
    .ldF 3385 7 192,
    .ldF 3384 7 200,
    .ldF 3383 7 208,
    .ldF 3382 7 216,
    .ldF 3381 7 224,
    .ldF 3380 7 232,
    .ldF 3410 7 240,
    .ldF 3411 7 248,
    .ldF 3412 7 256,
    .ldF 3413 7 264,
    .ldF 3414 7 272,
    .ldF 3415 7 280,
    .ldF 3416 7 288,
    .ldF 3417 7 296,
    .ldF 3418 7 304,
    .ldF 3419 7 312,
    .cvta 49 2,
    .madw 51 1 56 49,
    .ldF 208 51 0,
    .ldF 209 51 8,
    .ldF 210 51 16,
    .ldF 211 51 24,
    .ldF 212 51 32,
    .ldF 213 51 40,
    .ldF 214 51 48,
    .bin .mul 215 208 208,
    .una .rcp 218 215,
    .bin .mul 220 209 218,
    .bin .mul 223 210 218,
    .bin .mul 226 211 218,
    .immF 255 4620693217682128896,
    .bin .add 229 255 220,
    .una .rcp 232 229,
    .immF 236 4597174419628082972,
    .bin .mul 234 212 236,
    .bin .mul 237 232 234,
    .immF 242 4598175219545276416,
    .bin .mul 240 212 242,
    .bin .mul 243 232 240,
    .bin .add 246 255 223,
    .una .rcp 249 246,
    .bin .mul 251 234 249,
    .bin .add 254 255 226,
    .una .rcp 257 254,
    .bin .mul 259 240 257,
    .immF 264 4596373779694328218,
    .bin .mul 262 212 264,
    .bin .mul 265 232 262,
    .bin .mul 268 208 213,
    .immF 272 4607182418800017408,
    .bin .sub 271 272 214,
    .una .rcp 274 208,
    .bin .mul 276 271 274,
    .immF 294 4584664420663164928,
    .bit .ge 15 208 294,
    .imm32 374 1,
    .and32 16 374 15,
    .immF 282 4593671619917905920,
    .bit .le 19 208 282,
    .and32 20 16 19,
    .immF 304 0,
    .bit .ge 23 209 304,
    .and32 24 20 23,
    .bit .le 27 209 294,
    .and32 28 24 27,
    .bit .ge 31 210 304,
    .and32 32 28 31,
    .bit .le 35 210 294,
    .and32 36 32 35,
    .bit .ge 39 211 304,
    .and32 40 36 39,
    .bit .le 43 211 294,
    .and32 44 40 43,
    .immF 306 4602678819172646912,
    .bit .ge 47 212 306,
    .and32 48 44 47,
    .immF 298 4609434218613702656,
    .bit .le 51 212 298,
    .and32 52 48 51,
    .bit .ge 55 213 304,
    .and32 56 52 55,
    .immF 302 4625196817309499392,
    .bit .le 59 213 302,
    .and32 60 56 59,
    .bit .ge 63 214 304,
    .and32 64 60 63,
    .bit .le 67 214 306,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 374 1,
    .imm32 372 0,
    .movF 3344 3415,
    .movF 3345 3414,
    .movF 3346 3413,
    .movF 3347 3412,
    .movF 3348 3411,
    .movF 3349 3410,
    .movF 3350 3409,
    .movF 3351 3408,
    .movF 3352 3407,
    .movF 3353 3406,
    .movF 3354 3405,
    .movF 3355 3404,
    .movF 3356 3403,
    .movF 3357 3402,
    .movF 3358 3401,
    .movF 3359 3400,
    .movF 3360 3399,
    .movF 3361 3398,
    .movF 3362 3397,
    .movF 3363 3396,
    .movF 3364 3395,
    .movF 3365 3394,
    .movF 3366 3393,
    .movF 3367 3392,
    .movF 3368 3391,
    .movF 3369 3390,
    .movF 3370 3389,
    .movF 3371 3388,
    .movF 3372 3387,
    .movF 3373 3386,
    .movF 3374 3385,
    .movF 3375 3384,
    .movF 3376 3383,
    .movF 3377 3382,
    .movF 3378 3381,
    .movF 3379 3380], .next⟩,
  ⟨some 3, true, [
    .and32 74 374 68,
    .bin .mul 307 3368 208,
    .bin .mul 310 3369 208,
    .bin .mul 313 3370 208,
    .bin .mul 316 3371 208,
    .bin .mul 319 3372 208,
    .bin .mul 322 3373 208,
    .bin .mul 325 3374 208,
    .bin .mul 328 3375 208,
    .bin .mul 331 3376 208,
    .bin .mul 334 3377 208,
    .bin .mul 337 3378 208,
    .bin .mul 340 3379 208,
    .bin .sub 343 3349 268,
    .bin .mul 346 208 343,
    .bin .sub 349 3348 268,
    .bin .mul 352 208 349,
    .bin .sub 355 3347 268,
    .bin .mul 358 208 355,
    .bin .sub 361 3346 268,
    .bin .mul 364 208 361,
    .bin .sub 367 3345 268,
    .bin .mul 370 208 367,
    .bin .sub 373 3344 268,
    .bin .mul 376 208 373,
    .bin .sub 379 3350 3351,
    .bin .sub 382 307 310,
    .bin .add 385 379 382,
    .bin .sub 388 3356 3357,
    .bin .sub 391 325 328,
    .bin .add 394 388 391,
    .bin .sub 397 3362 3363,
    .bin .sub 400 346 352,
    .bin .add 403 397 400,
    .bin .mul 406 385 385,
    .bin .mul 409 394 394,
    .bin .add 412 406 409,
    .bin .mul 415 403 403,
    .bin .add 418 412 415,
    .immF 2683 4562146422526312448,
    .bin .sub 421 418 2683,
    .immF 2681 0,
    .bin .max 424 421 2681,
    .bin .add 427 2683 424,
    .una .sqrt 3416 427,
    .immF 2689 4603804719079489536,
    .bin .sub 432 3416 2689,
    .una .neg 435 432,
    .bin .mul 3417 237 435,
    .una .rcp 440 3416,
    .bin .mul 442 3417 440,
    .bin .mul 445 385 442,
    .immF 3303 4616189618054758400,
    .bin .mul 448 3303 445,
    .una .neg 451 448,
    .bin .mul 453 394 442,
    .bin .mul 456 3303 453,
    .una .neg 459 456,
    .bin .mul 461 403 442,
    .bin .mul 464 3303 461,
    .una .neg 467 464,
    .bin .sub 469 3350 3353,
    .bin .sub 472 307 316,
    .bin .add 475 469 472,
    .bin .sub 478 3356 3359,
    .bin .sub 481 325 334,
    .bin .add 484 478 481,
    .bin .sub 487 3362 3365,
    .bin .sub 490 346 364,
    .bin .add 493 487 490,
    .bin .mul 496 475 475,
    .bin .mul 499 484 484,
    .bin .add 502 496 499,
    .bin .mul 505 493 493,
    .bin .add 508 502 505,
    .bin .sub 511 508 2683,
    .bin .max 514 511 2681,
    .bin .add 517 2683 514,
    .una .sqrt 520 517,
    .bin .sub 522 520 2689,
    .una .neg 525 522,
    .bin .mul 527 243 525,
    .una .rcp 530 520,
    .bin .mul 532 527 530,
    .bin .mul 535 475 532,
    .bin .mul 538 3303 535,
    .bin .add 541 448 538,
    .una .neg 544 538,
    .bin .mul 546 484 532,
    .bin .mul 549 3303 546,
    .bin .add 552 456 549,
    .una .neg 555 549,
    .bin .mul 557 493 532,
    .bin .mul 560 3303 557,
    .bin .add 563 464 560,
    .una .neg 566 560,
    .bin .sub 568 3350 3354,
    .bin .sub 571 307 319,
    .bin .add 574 568 571,
    .bin .sub 577 3356 3360,
    .bin .sub 580 325 337,
    .bin .add 583 577 580,
    .bin .sub 586 3362 3366,
    .bin .sub 589 346 370,
    .bin .add 592 586 589,
    .bin .mul 595 574 574,
    .bin .mul 598 583 583,
    .bin .add 601 595 598,
    .bin .mul 604 592 592,
    .bin .add 607 601 604,
    .bin .sub 610 607 2683,
    .bin .max 613 610 2681,
    .bin .add 616 2683 613,
    .una .sqrt 619 616,
    .immF 2373 4606136534135933632,
    .bin .sub 621 619 2373,
    .una .neg 624 621,
    .bin .mul 626 251 624,
    .una .rcp 629 619,
    .bin .mul 631 626 629,
    .bin .mul 634 574 631,
    .bin .mul 637 3303 634,
    .bin .add 640 541 637,
    .una .neg 643 637,
    .bin .mul 645 583 631,
    .bin .mul 648 3303 645,
    .bin .add 651 552 648,
    .una .neg 654 648,
    .bin .mul 656 592 631,
    .bin .mul 659 3303 656,
    .bin .add 662 563 659,
    .una .neg 665 659,
    .bin .sub 667 3351 3353,
    .bin .sub 670 310 316,
    .bin .add 673 667 670,
    .bin .sub 676 3357 3359,
    .bin .sub 679 328 334,
    .bin .add 682 676 679,
    .bin .sub 685 3363 3365,
    .bin .sub 688 352 364,
    .bin .add 691 685 688,
    .bin .mul 694 673 673,
    .bin .mul 697 682 682,
    .bin .add 700 694 697,
    .bin .mul 703 691 691,
    .bin .add 706 700 703,
    .bin .sub 709 706 2683,
    .bin .max 712 709 2681,
    .bin .add 715 2683 712,
    .una .sqrt 718 715,
    .bin .sub 720 718 2373,
    .una .neg 723 720,
    .bin .mul 725 251 723,
    .una .rcp 728 718,
    .bin .mul 730 725 728,
    .bin .mul 733 673 730,
    .bin .mul 736 3303 733,
    .bin .add 739 451 736,
    .bin .sub 742 544 736,
    .bin .mul 745 682 730,
    .bin .mul 748 3303 745,
    .bin .add 751 459 748,
    .bin .sub 754 555 748,
    .bin .mul 757 691 730,
    .bin .mul 760 3303 757,
    .bin .add 763 467 760,
    .bin .sub 766 566 760,
    .bin .sub 769 3350 3352,
    .bin .sub 772 307 313,
    .bin .add 775 769 772,
    .bin .sub 778 3356 3358,
    .bin .sub 781 325 331,
    .bin .add 784 778 781,
    .bin .sub 787 3362 3364,
    .bin .sub 790 346 358,
    .bin .add 793 787 790,
    .bin .mul 796 775 775,
    .bin .mul 799 784 784,
    .bin .add 802 796 799,
    .bin .mul 805 793 793,
    .bin .add 808 802 805,
    .bin .sub 811 808 2683,
    .bin .max 814 811 2681,
    .bin .add 817 2683 814,
    .una .sqrt 820 817,
    .immF 2600 4608308318706860032,
    .bin .sub 822 820 2600,
    .una .neg 825 822,
    .bin .mul 827 259 825,
    .una .rcp 830 820,
    .bin .mul 832 827 830,
    .bin .mul 835 775 832,
    .bin .mul 838 3303 835,
    .bin .add 841 640 838,
    .una .neg 844 838,
    .bin .mul 846 784 832,
    .bin .mul 849 3303 846,
    .bin .add 852 651 849,
    .una .neg 855 849,
    .bin .mul 857 793 832,
    .bin .mul 860 3303 857,
    .bin .add 863 662 860,
    .una .neg 866 860,
    .bin .sub 868 3351 3352,
    .bin .sub 871 310 313,
    .bin .add 874 868 871,
    .bin .sub 877 3357 3358,
    .bin .sub 880 328 331,
    .bin .add 883 877 880,
    .bin .sub 886 3363 3364,
    .bin .sub 889 352 358,
    .bin .add 892 886 889,
    .bin .mul 895 874 874,
    .bin .mul 898 883 883,
    .bin .add 901 895 898,
    .bin .mul 904 892 892,
    .bin .add 907 901 904,
    .bin .sub 910 907 2683,
    .bin .max 913 910 2681,
    .bin .add 916 2683 913,
    .una .sqrt 919 916,
    .bin .sub 921 919 2689,
    .una .neg 924 921,
    .bin .mul 926 237 924,
    .una .rcp 929 919,
    .bin .mul 931 926 929,
    .bin .mul 934 874 931,
    .bin .mul 937 3303 934,
    .bin .add 940 739 937,
    .bin .sub 943 844 937,
    .bin .mul 946 883 931,
    .bin .mul 949 3303 946,
    .bin .add 952 751 949,
    .bin .sub 955 855 949,
    .bin .mul 958 892 931,
    .bin .mul 961 3303 958,
    .bin .add 964 763 961,
    .bin .sub 967 866 961,
    .bin .sub 970 3351 3354,
    .bin .sub 973 310 319,
    .bin .add 976 970 973,
    .bin .sub 979 3357 3360,
    .bin .sub 982 328 337,
    .bin .add 985 979 982,
    .bin .sub 988 3363 3366,
    .bin .sub 991 352 370,
    .bin .add 994 988 991,
    .bin .mul 997 976 976,
    .bin .mul 1000 985 985,
    .bin .add 1003 997 1000,
    .bin .mul 1006 994 994,
    .bin .add 1009 1003 1006,
    .bin .sub 1012 1009 2683,
    .bin .max 1015 1012 2681,
    .bin .add 1018 2683 1015,
    .una .sqrt 1021 1018,
    .bin .sub 1023 1021 2689,
    .una .neg 1026 1023,
    .bin .mul 1028 265 1026,
    .una .rcp 1031 1021,
    .bin .mul 1033 1028 1031,
    .bin .mul 1036 976 1033,
    .bin .mul 1039 3303 1036,
    .bin .add 1042 940 1039,
    .bin .sub 1045 643 1039,
    .bin .mul 1048 985 1033,
    .bin .mul 1051 3303 1048,
    .bin .add 1054 952 1051,
    .bin .sub 1057 654 1051,
    .bin .mul 1060 994 1033,
    .bin .mul 1063 3303 1060,
    .bin .add 1066 964 1063,
    .bin .sub 1069 665 1063,
    .bin .sub 1072 3351 3355,
    .bin .sub 1075 310 322,
    .bin .add 1078 1072 1075,
    .bin .sub 1081 3357 3361,
    .bin .sub 1084 328 340,
    .bin .add 1087 1081 1084,
    .bin .sub 1090 3363 3367,
    .bin .sub 1093 352 376,
    .bin .add 1096 1090 1093,
    .bin .mul 1099 1078 1078,
    .bin .mul 1102 1087 1087,
    .bin .add 1105 1099 1102,
    .bin .mul 1108 1096 1096,
    .bin .add 1111 1105 1108,
    .bin .sub 1114 1111 2683,
    .bin .max 1117 1114 2681,
    .bin .add 1120 2683 1117,
    .una .sqrt 1123 1120,
    .bin .sub 1125 1123 2373,
    .una .neg 1128 1125,
    .bin .mul 1130 251 1128,
    .una .rcp 1133 1123,
    .bin .mul 1135 1130 1133,
    .bin .mul 1138 1078 1135,
    .bin .mul 1141 3303 1138,
    .bin .add 1144 1042 1141,
    .bin .mul 1147 1087 1135,
    .bin .mul 1150 3303 1147,
    .bin .add 1153 1054 1150,
    .bin .mul 1156 1096 1135,
    .bin .mul 1159 3303 1156,
    .bin .add 1162 1066 1159,
    .bin .sub 1165 3352 3354,
    .bin .sub 1168 313 319,
    .bin .add 1171 1165 1168,
    .bin .sub 1174 3358 3360,
    .bin .sub 1177 331 337,
    .bin .add 1180 1174 1177,
    .bin .sub 1183 3364 3366,
    .bin .sub 1186 358 370,
    .bin .add 1189 1183 1186,
    .bin .mul 1192 1171 1171,
    .bin .mul 1195 1180 1180,
    .bin .add 1198 1192 1195,
    .bin .mul 1201 1189 1189,
    .bin .add 1204 1198 1201,
    .bin .sub 1207 1204 2683,
    .bin .max 1210 1207 2681,
    .bin .add 1213 2683 1210,
    .una .sqrt 1216 1213,
    .bin .sub 1218 1216 2373,
    .una .neg 1221 1218,
    .bin .mul 1223 251 1221,
    .una .rcp 1226 1216,
    .bin .mul 1228 1223 1226,
    .bin .mul 1231 1171 1228,
    .bin .mul 1234 3303 1231,
    .bin .add 1237 943 1234,
    .bin .sub 1240 1045 1234,
    .bin .mul 1243 1180 1228,
    .bin .mul 1246 3303 1243,
    .bin .add 1249 955 1246,
    .bin .sub 1252 1057 1246,
    .bin .mul 1255 1189 1228,
    .bin .mul 1258 3303 1255,
    .bin .add 1261 967 1258,
    .bin .sub 1264 1069 1258,
    .bin .sub 1267 3352 3355,
    .bin .sub 1270 313 322,
    .bin .add 1273 1267 1270,
    .bin .sub 1276 3358 3361,
    .bin .sub 1279 331 340,
    .bin .add 1282 1276 1279,
    .bin .sub 1285 3364 3367,
    .bin .sub 1288 358 376,
    .bin .add 1291 1285 1288,
    .bin .mul 1294 1273 1273,
    .bin .mul 1297 1282 1282,
    .bin .add 1300 1294 1297,
    .bin .mul 1303 1291 1291,
    .bin .add 1306 1300 1303,
    .bin .sub 1309 1306 2683,
    .bin .max 1312 1309 2681,
    .bin .add 1315 2683 1312,
    .una .sqrt 1318 1315,
    .bin .sub 1320 1318 2689,
    .una .neg 1323 1320,
    .bin .mul 1325 243 1323,
    .una .rcp 1328 1318,
    .bin .mul 1330 1325 1328,
    .bin .mul 1333 1273 1330,
    .bin .mul 1336 3303 1333,
    .bin .add 1339 1237 1336,
    .bin .mul 1342 1282 1330,
    .bin .mul 1345 3303 1342,
    .bin .add 1348 1249 1345,
    .bin .mul 1351 1291 1330,
    .bin .mul 1354 3303 1351,
    .bin .add 1357 1261 1354,
    .bin .sub 1360 3353 3354,
    .bin .sub 1363 316 319,
    .bin .add 1366 1360 1363,
    .bin .sub 1369 3359 3360,
    .bin .sub 1372 334 337,
    .bin .add 1375 1369 1372,
    .bin .sub 1378 3365 3366,
    .bin .sub 1381 364 370,
    .bin .add 1384 1378 1381,
    .bin .mul 1387 1366 1366,
    .bin .mul 1390 1375 1375,
    .bin .add 1393 1387 1390,
    .bin .mul 1396 1384 1384,
    .bin .add 1399 1393 1396,
    .bin .sub 1402 1399 2683,
    .bin .max 1405 1402 2681,
    .bin .add 1408 2683 1405,
    .una .sqrt 1411 1408,
    .bin .sub 1413 1411 2689,
    .una .neg 1416 1413,
    .bin .mul 1418 237 1416,
    .una .rcp 1421 1411,
    .bin .mul 1423 1418 1421,
    .bin .mul 1426 1366 1423,
    .bin .mul 1429 3303 1426,
    .bin .add 1432 742 1429,
    .bin .sub 1435 1240 1429,
    .bin .mul 1438 1375 1423,
    .bin .mul 1441 3303 1438,
    .bin .add 1444 754 1441,
    .bin .sub 1447 1252 1441,
    .bin .mul 1450 1384 1423,
    .bin .mul 1453 3303 1450,
    .bin .add 1456 766 1453,
    .bin .sub 1459 1264 1453,
    .bin .sub 1462 3353 3355,
    .bin .sub 1465 316 322,
    .bin .add 1468 1462 1465,
    .bin .sub 1471 3359 3361,
    .bin .sub 1474 334 340,
    .bin .add 1477 1471 1474,
    .bin .sub 1480 3365 3367,
    .bin .sub 1483 364 376,
    .bin .add 1486 1480 1483,
    .bin .mul 1489 1468 1468,
    .bin .mul 1492 1477 1477,
    .bin .add 1495 1489 1492,
    .bin .mul 1498 1486 1486,
    .bin .add 1501 1495 1498,
    .bin .sub 1504 1501 2683,
    .bin .max 1507 1504 2681,
    .bin .add 1510 2683 1507,
    .una .sqrt 1513 1510,
    .bin .sub 1515 1513 2600,
    .una .neg 1518 1515,
    .bin .mul 1520 259 1518,
    .una .rcp 1523 1513,
    .bin .mul 1525 1520 1523,
    .bin .mul 1528 1468 1525,
    .bin .mul 1531 3303 1528,
    .bin .add 1534 1432 1531,
    .bin .mul 1537 1477 1525,
    .bin .mul 1540 3303 1537,
    .bin .add 1543 1444 1540,
    .bin .mul 1546 1486 1525,
    .bin .mul 1549 3303 1546,
    .bin .add 1552 1456 1549,
    .bin .sub 1555 3354 3355,
    .bin .sub 1558 319 322,
    .bin .add 1561 1555 1558,
    .bin .sub 1564 3360 3361,
    .bin .sub 1567 337 340,
    .bin .add 1570 1564 1567,
    .bin .sub 1573 3366 3367,
    .bin .sub 1576 370 376,
    .bin .add 1579 1573 1576,
    .bin .mul 1582 1561 1561,
    .bin .mul 1585 1570 1570,
    .bin .add 1588 1582 1585,
    .bin .mul 1591 1579 1579,
    .bin .add 1594 1588 1591,
    .bin .sub 1597 1594 2683,
    .bin .max 1600 1597 2681,
    .bin .add 1603 2683 1600,
    .una .sqrt 1606 1603,
    .bin .sub 1608 1606 2689,
    .una .neg 1611 1608,
    .bin .mul 1613 237 1611,
    .una .rcp 1616 1606,
    .bin .mul 1618 1613 1616,
    .bin .mul 1621 1561 1618,
    .bin .mul 1624 3303 1621,
    .bin .add 1627 1435 1624,
    .bin .mul 1630 1570 1618,
    .bin .mul 1633 3303 1630,
    .bin .add 1636 1447 1633,
    .bin .mul 1639 1579 1618,
    .bin .mul 1642 3303 1639,
    .bin .add 1645 1459 1642,
    .bin .add 1648 307 841,
    .bin .add 1651 310 1144,
    .bin .add 1654 313 1339,
    .bin .add 1657 316 1534,
    .bin .add 1660 319 1627,
    .bin .add 1663 325 852,
    .bin .add 1666 328 1153,
    .bin .add 1669 331 1348,
    .bin .add 1672 334 1543,
    .bin .add 1675 337 1636,
    .bin .add 1678 346 863,
    .bin .add 1681 352 1162,
    .bin .add 1684 358 1357,
    .bin .add 1687 364 1552,
    .bin .add 1690 370 1645,
    .bin .sub 1693 1648 1651,
    .bin .add 1696 379 1693,
    .bin .sub 1699 1663 1666,
    .bin .add 1702 388 1699,
    .bin .sub 1705 1678 1681,
    .bin .add 1708 397 1705,
    .bin .mul 1711 1696 1696,
    .bin .mul 1714 1702 1702,
    .bin .add 1717 1711 1714,
    .bin .mul 1720 1708 1708,
    .bin .add 1723 1717 1720,
    .bin .sub 1726 1723 2683,
    .bin .max 1729 1726 2681,
    .bin .add 1732 2683 1729,
    .una .sqrt 3418 1732,
    .bin .sub 1737 3418 2689,
    .una .neg 1740 1737,
    .bin .mul 1742 220 3417,
    .bin .sub 1745 1740 1742,
    .bin .mul 3419 237 1745,
    .una .rcp 1751 3418,
    .bin .mul 1753 3419 1751,
    .bin .mul 1756 1696 1753,
    .bin .mul 1759 3303 1756,
    .bin .sub 1762 1648 1657,
    .bin .add 1765 469 1762,
    .bin .sub 1768 1663 1672,
    .bin .add 1771 478 1768,
    .bin .sub 1774 1678 1687,
    .bin .add 1777 487 1774,
    .bin .mul 1780 1765 1765,
    .bin .mul 1783 1771 1771,
    .bin .add 1786 1780 1783,
    .bin .mul 1789 1777 1777,
    .bin .add 1792 1786 1789,
    .bin .sub 1795 1792 2683,
    .bin .max 1798 1795 2681,
    .bin .add 1801 2683 1798,
    .una .sqrt 1804 1801,
    .bin .sub 1806 1804 2689,
    .una .neg 1809 1806,
    .bin .mul 1811 220 527,
    .bin .sub 1814 1809 1811,
    .bin .mul 1817 243 1814,
    .una .rcp 1820 1804,
    .bin .mul 1822 1817 1820,
    .bin .mul 1825 1765 1822,
    .bin .mul 1828 3303 1825,
    .bin .add 1831 1759 1828,
    .bin .sub 1834 1648 1660,
    .bin .add 1837 568 1834,
    .bin .sub 1840 1663 1675,
    .bin .add 1843 577 1840,
    .bin .sub 1846 1678 1690,
    .bin .add 1849 586 1846,
    .bin .mul 1852 1837 1837,
    .bin .mul 1855 1843 1843,
    .bin .add 1858 1852 1855,
    .bin .mul 1861 1849 1849,
    .bin .add 1864 1858 1861,
    .bin .sub 1867 1864 2683,
    .bin .max 1870 1867 2681,
    .bin .add 1873 2683 1870,
    .una .sqrt 1876 1873,
    .bin .sub 1878 1876 2373,
    .una .neg 1881 1878,
    .bin .mul 1883 223 626,
    .bin .sub 1886 1881 1883,
    .bin .mul 1889 251 1886,
    .una .rcp 1892 1876,
    .bin .mul 1894 1889 1892,
    .bin .mul 1897 1837 1894,
    .bin .mul 1900 3303 1897,
    .bin .add 1903 1831 1900,
    .bin .sub 1906 1648 1654,
    .bin .add 1909 769 1906,
    .bin .sub 1912 1663 1669,
    .bin .add 1915 778 1912,
    .bin .sub 1918 1678 1684,
    .bin .add 1921 787 1918,
    .bin .mul 1924 1909 1909,
    .bin .mul 1927 1915 1915,
    .bin .add 1930 1924 1927,
    .bin .mul 1933 1921 1921,
    .bin .add 1936 1930 1933,
    .bin .sub 1939 1936 2683,
    .bin .max 1942 1939 2681,
    .bin .add 1945 2683 1942,
    .una .sqrt 1948 1945,
    .bin .sub 1950 1948 2600,
    .una .neg 1953 1950,
    .bin .mul 1955 226 827,
    .bin .sub 1958 1953 1955,
    .bin .mul 1961 259 1958,
    .una .rcp 1964 1948,
    .bin .mul 1966 1961 1964,
    .bin .mul 1969 1909 1966,
    .bin .mul 1972 3303 1969,
    .bin .add 1975 1903 1972,
    .bin .add 1978 1648 1975,
    .bin .add 3409 3350 1978,
    .una .neg 1984 1141,
    .una .neg 1986 1150,
    .una .neg 1988 1159,
    .bin .sub 1990 1984 1336,
    .bin .sub 1993 1986 1345,
    .bin .sub 1996 1988 1354,
    .bin .sub 1999 1990 1531,
    .bin .sub 2002 1993 1540,
    .bin .sub 2005 1996 1549,
    .bin .sub 2008 1999 1624,
    .bin .sub 2011 2002 1633,
    .bin .sub 2014 2005 1642,
    .bin .add 2017 322 2008,
    .bin .add 2020 340 2011,
    .bin .add 2023 376 2014,
    .una .neg 2026 1759,
    .bin .sub 2028 1651 1657,
    .bin .add 2031 667 2028,
    .bin .sub 2034 1666 1672,
    .bin .add 2037 676 2034,
    .bin .sub 2040 1681 1687,
    .bin .add 2043 685 2040,
    .bin .mul 2046 2031 2031,
    .bin .mul 2049 2037 2037,
    .bin .add 2052 2046 2049,
    .bin .mul 2055 2043 2043,
    .bin .add 2058 2052 2055,
    .bin .sub 2061 2058 2683,
    .bin .max 2064 2061 2681,
    .bin .add 2067 2683 2064,
    .una .sqrt 2070 2067,
    .bin .sub 2072 2070 2373,
    .una .neg 2075 2072,
    .bin .mul 2077 223 725,
    .bin .sub 2080 2075 2077,
    .bin .mul 2083 251 2080,
    .una .rcp 2086 2070,
    .bin .mul 2088 2083 2086,
    .bin .mul 2091 2031 2088,
    .bin .mul 2094 3303 2091,
    .bin .add 2097 2026 2094,
    .bin .sub 2100 1651 1654,
    .bin .add 2103 868 2100,
    .bin .sub 2106 1666 1669,
    .bin .add 2109 877 2106,
    .bin .sub 2112 1681 1684,
    .bin .add 2115 886 2112,
    .bin .mul 2118 2103 2103,
    .bin .mul 2121 2109 2109,
    .bin .add 2124 2118 2121,
    .bin .mul 2127 2115 2115,
    .bin .add 2130 2124 2127,
    .bin .sub 2133 2130 2683,
    .bin .max 2136 2133 2681,
    .bin .add 2139 2683 2136,
    .una .sqrt 2142 2139,
    .bin .sub 2144 2142 2689,
    .una .neg 2147 2144,
    .bin .mul 2149 220 926,
    .bin .sub 2152 2147 2149,
    .bin .mul 2155 237 2152,
    .una .rcp 2158 2142,
    .bin .mul 2160 2155 2158,
    .bin .mul 2163 2103 2160,
    .bin .mul 2166 3303 2163,
    .bin .add 2169 2097 2166,
    .bin .sub 2172 1651 1660,
    .bin .add 2175 970 2172,
    .bin .sub 2178 1666 1675,
    .bin .add 2181 979 2178,
    .bin .sub 2184 1681 1690,
    .bin .add 2187 988 2184,
    .bin .mul 2190 2175 2175,
    .bin .mul 2193 2181 2181,
    .bin .add 2196 2190 2193,
    .bin .mul 2199 2187 2187,
    .bin .add 2202 2196 2199,
    .bin .sub 2205 2202 2683,
    .bin .max 2208 2205 2681,
    .bin .add 2211 2683 2208,
    .una .sqrt 2214 2211,
    .bin .sub 2216 2214 2689,
    .una .neg 2219 2216,
    .bin .mul 2221 220 1028,
    .bin .sub 2224 2219 2221,
    .bin .mul 2227 265 2224,
    .una .rcp 2230 2214,
    .bin .mul 2232 2227 2230,
    .bin .mul 2235 2175 2232,
    .bin .mul 2238 3303 2235,
    .bin .add 2241 2169 2238,
    .bin .sub 2244 1651 2017,
    .bin .add 2247 1072 2244,
    .bin .sub 2250 1666 2020,
    .bin .add 2253 1081 2250,
    .bin .sub 2256 1681 2023,
    .bin .add 2259 1090 2256,
    .bin .mul 2262 2247 2247,
    .bin .mul 2265 2253 2253,
    .bin .add 2268 2262 2265,
    .bin .mul 2271 2259 2259,
    .bin .add 2274 2268 2271,
    .bin .sub 2277 2274 2683,
    .bin .max 2280 2277 2681,
    .bin .add 2283 2683 2280,
    .una .sqrt 2286 2283,
    .bin .sub 2288 2286 2373,
    .una .neg 2291 2288,
    .bin .mul 2293 223 1130,
    .bin .sub 2296 2291 2293,
    .bin .mul 2299 251 2296,
    .una .rcp 2302 2286,
    .bin .mul 2304 2299 2302,
    .bin .mul 2307 2247 2304,
    .bin .mul 2310 3303 2307,
    .bin .add 2313 2241 2310,
    .bin .add 2316 1651 2313,
    .bin .add 3408 3351 2316,
    .una .neg 2322 1972,
    .bin .sub 2324 2322 2166,
    .bin .sub 2327 1654 1660,
    .bin .add 2330 1165 2327,
    .bin .sub 2333 1669 1675,
    .bin .add 2336 1174 2333,
    .bin .sub 2339 1684 1690,
    .bin .add 2342 1183 2339,
    .bin .mul 2345 2330 2330,
    .bin .mul 2348 2336 2336,
    .bin .add 2351 2345 2348,
    .bin .mul 2354 2342 2342,
    .bin .add 2357 2351 2354,
    .bin .sub 2360 2357 2683,
    .bin .max 2363 2360 2681,
    .bin .add 2366 2683 2363,
    .una .sqrt 2369 2366,
    .bin .sub 2371 2369 2373,
    .una .neg 2374 2371,
    .bin .mul 2376 223 1223,
    .bin .sub 2379 2374 2376,
    .bin .mul 2382 251 2379,
    .una .rcp 2385 2369,
    .bin .mul 2387 2382 2385,
    .bin .mul 2390 2330 2387,
    .bin .mul 2393 3303 2390,
    .bin .add 2396 2324 2393,
    .bin .sub 2399 1654 2017,
    .bin .add 2402 1267 2399,
    .bin .sub 2405 1669 2020,
    .bin .add 2408 1276 2405,
    .bin .sub 2411 1684 2023,
    .bin .add 2414 1285 2411,
    .bin .mul 2417 2402 2402,
    .bin .mul 2420 2408 2408,
    .bin .add 2423 2417 2420,
    .bin .mul 2426 2414 2414,
    .bin .add 2429 2423 2426,
    .bin .sub 2432 2429 2683,
    .bin .max 2435 2432 2681,
    .bin .add 2438 2683 2435,
    .una .sqrt 2441 2438,
    .bin .sub 2443 2441 2689,
    .una .neg 2446 2443,
    .bin .mul 2448 220 1325,
    .bin .sub 2451 2446 2448,
    .bin .mul 2454 243 2451,
    .una .rcp 2457 2441,
    .bin .mul 2459 2454 2457,
    .bin .mul 2462 2402 2459,
    .bin .mul 2465 3303 2462,
    .bin .add 2468 2396 2465,
    .bin .add 2471 1654 2468,
    .bin .add 3407 3352 2471,
    .una .neg 2477 1828,
    .bin .sub 2479 2477 2094,
    .bin .sub 2482 1657 1660,
    .bin .add 2485 1360 2482,
    .bin .sub 2488 1672 1675,
    .bin .add 2491 1369 2488,
    .bin .sub 2494 1687 1690,
    .bin .add 2497 1378 2494,
    .bin .mul 2500 2485 2485,
    .bin .mul 2503 2491 2491,
    .bin .add 2506 2500 2503,
    .bin .mul 2509 2497 2497,
    .bin .add 2512 2506 2509,
    .bin .sub 2515 2512 2683,
    .bin .max 2518 2515 2681,
    .bin .add 2521 2683 2518,
    .una .sqrt 2524 2521,
    .bin .sub 2526 2524 2689,
    .una .neg 2529 2526,
    .bin .mul 2531 220 1418,
    .bin .sub 2534 2529 2531,
    .bin .mul 2537 237 2534,
    .una .rcp 2540 2524,
    .bin .mul 2542 2537 2540,
    .bin .mul 2545 2485 2542,
    .bin .mul 2548 3303 2545,
    .bin .add 2551 2479 2548,
    .bin .sub 2554 1657 2017,
    .bin .add 2557 1462 2554,
    .bin .sub 2560 1672 2020,
    .bin .add 2563 1471 2560,
    .bin .sub 2566 1687 2023,
    .bin .add 2569 1480 2566,
    .bin .mul 2572 2557 2557,
    .bin .mul 2575 2563 2563,
    .bin .add 2578 2572 2575,
    .bin .mul 2581 2569 2569,
    .bin .add 2584 2578 2581,
    .bin .sub 2587 2584 2683,
    .bin .max 2590 2587 2681,
    .bin .add 2593 2683 2590,
    .una .sqrt 2596 2593,
    .bin .sub 2598 2596 2600,
    .una .neg 2601 2598,
    .bin .mul 2603 226 1520,
    .bin .sub 2606 2601 2603,
    .bin .mul 2609 259 2606,
    .una .rcp 2612 2596,
    .bin .mul 2614 2609 2612,
    .bin .mul 2617 2557 2614,
    .bin .mul 2620 3303 2617,
    .bin .add 2623 2551 2620,
    .bin .add 2626 1657 2623,
    .bin .add 3406 3353 2626,
    .una .neg 2632 1900,
    .bin .sub 2634 2632 2238,
    .bin .sub 2637 2634 2393,
    .bin .sub 2640 2637 2548,
    .bin .sub 2643 1660 2017,
    .bin .add 2646 1555 2643,
    .bin .sub 2649 1675 2020,
    .bin .add 2652 1564 2649,
    .bin .sub 2655 1690 2023,
    .bin .add 2658 1573 2655,
    .bin .mul 2661 2646 2646,
    .bin .mul 2664 2652 2652,
    .bin .add 2667 2661 2664,
    .bin .mul 2670 2658 2658,
    .bin .add 2673 2667 2670,
    .bin .sub 2676 2673 2683,
    .bin .max 2679 2676 2681,
    .bin .add 2682 2683 2679,
    .una .sqrt 2685 2682,
    .bin .sub 2687 2685 2689,
    .una .neg 2690 2687,
    .bin .mul 2692 220 1613,
    .bin .sub 2695 2690 2692,
    .bin .mul 2698 237 2695,
    .una .rcp 2701 2685,
    .bin .mul 2703 2698 2701,
    .bin .mul 2706 2646 2703,
    .bin .mul 2709 3303 2706,
    .bin .add 2712 2640 2709,
    .bin .add 2715 1660 2712,
    .bin .add 3405 3354 2715,
    .una .neg 2721 2310,
    .bin .sub 2723 2721 2465,
    .bin .sub 2726 2723 2620,
    .bin .sub 2729 2726 2709,
    .bin .add 2732 2017 2729,
    .bin .add 3404 3355 2732,
    .bin .mul 2738 1702 1753,
    .bin .mul 2741 3303 2738,
    .bin .mul 2744 1771 1822,
    .bin .mul 2747 3303 2744,
    .bin .add 2750 2741 2747,
    .bin .mul 2753 1843 1894,
    .bin .mul 2756 3303 2753,
    .bin .add 2759 2750 2756,
    .bin .mul 2762 1915 1966,
    .bin .mul 2765 3303 2762,
    .bin .add 2768 2759 2765,
    .bin .add 2771 1663 2768,
    .bin .add 3403 3356 2771,
    .una .neg 2777 2741,
    .bin .mul 2779 2037 2088,
    .bin .mul 2782 3303 2779,
    .bin .add 2785 2777 2782,
    .bin .mul 2788 2109 2160,
    .bin .mul 2791 3303 2788,
    .bin .add 2794 2785 2791,
    .bin .mul 2797 2181 2232,
    .bin .mul 2800 3303 2797,
    .bin .add 2803 2794 2800,
    .bin .mul 2806 2253 2304,
    .bin .mul 2809 3303 2806,
    .bin .add 2812 2803 2809,
    .bin .add 2815 1666 2812,
    .bin .add 3402 3357 2815,
    .una .neg 2821 2765,
    .bin .sub 2823 2821 2791,
    .bin .mul 2826 2336 2387,
    .bin .mul 2829 3303 2826,
    .bin .add 2832 2823 2829,
    .bin .mul 2835 2408 2459,
    .bin .mul 2838 3303 2835,
    .bin .add 2841 2832 2838,
    .bin .add 2844 1669 2841,
    .bin .add 3401 3358 2844,
    .una .neg 2850 2747,
    .bin .sub 2852 2850 2782,
    .bin .mul 2855 2491 2542,
    .bin .mul 2858 3303 2855,
    .bin .add 2861 2852 2858,
    .bin .mul 2864 2563 2614,
    .bin .mul 2867 3303 2864,
    .bin .add 2870 2861 2867,
    .bin .add 2873 1672 2870,
    .bin .add 3400 3359 2873,
    .una .neg 2879 2756,
    .bin .sub 2881 2879 2800,
    .bin .sub 2884 2881 2829,
    .bin .sub 2887 2884 2858,
    .bin .mul 2890 2652 2703,
    .bin .mul 2893 3303 2890,
    .bin .add 2896 2887 2893,
    .bin .add 2899 1675 2896,
    .bin .add 3399 3360 2899,
    .una .neg 2905 2809,
    .bin .sub 2907 2905 2838,
    .bin .sub 2910 2907 2867,
    .bin .sub 2913 2910 2893,
    .bin .add 2916 2020 2913,
    .bin .add 3398 3361 2916,
    .bin .mul 2922 1708 1753,
    .bin .mul 2925 3303 2922,
    .bin .mul 2928 1777 1822,
    .bin .mul 2931 3303 2928,
    .bin .add 2934 2925 2931,
    .bin .mul 2937 1849 1894,
    .bin .mul 2940 3303 2937,
    .bin .add 2943 2934 2940,
    .bin .mul 2946 1921 1966,
    .bin .mul 2949 3303 2946,
    .bin .add 2952 2943 2949,
    .bin .add 2955 1678 2952,
    .bin .add 3397 3362 2955,
    .una .neg 2961 2925,
    .bin .mul 2963 2043 2088,
    .bin .mul 2966 3303 2963,
    .bin .add 2969 2961 2966,
    .bin .mul 2972 2115 2160,
    .bin .mul 2975 3303 2972,
    .bin .add 2978 2969 2975,
    .bin .mul 2981 2187 2232,
    .bin .mul 2984 3303 2981,
    .bin .add 2987 2978 2984,
    .bin .mul 2990 2259 2304,
    .bin .mul 2993 3303 2990,
    .bin .add 2996 2987 2993,
    .bin .add 2999 1681 2996,
    .bin .add 3396 3363 2999,
    .una .neg 3005 2949,
    .bin .sub 3007 3005 2975,
    .bin .mul 3010 2342 2387,
    .bin .mul 3013 3303 3010,
    .bin .add 3016 3007 3013,
    .bin .mul 3019 2414 2459,
    .bin .mul 3022 3303 3019,
    .bin .add 3025 3016 3022,
    .bin .add 3028 1684 3025,
    .bin .add 3395 3364 3028,
    .una .neg 3034 2931,
    .bin .sub 3036 3034 2966,
    .bin .mul 3039 2497 2542,
    .bin .mul 3042 3303 3039,
    .bin .add 3045 3036 3042,
    .bin .mul 3048 2569 2614,
    .bin .mul 3051 3303 3048,
    .bin .add 3054 3045 3051,
    .bin .add 3057 1687 3054,
    .bin .add 3394 3365 3057,
    .una .neg 3063 2940,
    .bin .sub 3065 3063 2984,
    .bin .sub 3068 3065 3013,
    .bin .sub 3071 3068 3042,
    .bin .mul 3074 2658 2703,
    .bin .mul 3077 3303 3074,
    .bin .add 3080 3071 3077,
    .bin .add 3083 1690 3080,
    .bin .add 3393 3366 3083,
    .una .neg 3089 2993,
    .bin .sub 3091 3089 3022,
    .bin .sub 3094 3091 3051,
    .bin .sub 3097 3094 3077,
    .bin .add 3100 2023 3097,
    .bin .add 3392 3367 3100,
    .bin .mul 3391 1978 276,
    .bin .mul 3390 2316 276,
    .bin .mul 3389 2471 276,
    .bin .mul 3388 2626 276,
    .bin .mul 3387 2715 276,
    .bin .mul 3386 2732 276,
    .bin .mul 3385 2771 276,
    .bin .mul 3384 2815 276,
    .bin .mul 3383 2844 276,
    .bin .mul 3382 2873 276,
    .bin .mul 3381 2899 276,
    .bin .mul 3380 2916 276,
    .bin .mul 3410 2955 276,
    .bin .mul 3411 2999 276,
    .bin .mul 3412 3028 276,
    .bin .mul 3413 3057 276,
    .bin .mul 3414 3083 276,
    .bin .mul 3415 3100 276,
    .immF 3229 13835058055282163712,
    .bit .ge 77 3350 3229,
    .and32 78 74 77,
    .immF 3231 4611686018427387904,
    .bit .le 81 3350 3231,
    .and32 82 78 81,
    .bit .ge 85 3351 3229,
    .and32 86 82 85,
    .bit .le 89 3351 3231,
    .and32 90 86 89,
    .bit .ge 93 3352 3229,
    .and32 94 90 93,
    .bit .le 97 3352 3231,
    .and32 98 94 97,
    .bit .ge 101 3353 3229,
    .and32 102 98 101,
    .bit .le 105 3353 3231,
    .and32 106 102 105,
    .bit .ge 109 3354 3229,
    .and32 110 106 109,
    .bit .le 113 3354 3231,
    .and32 114 110 113,
    .bit .ge 117 3355 3229,
    .and32 118 114 117,
    .bit .le 121 3355 3231,
    .and32 122 118 121,
    .bit .ge 125 3356 3229,
    .and32 126 122 125,
    .bit .le 129 3356 3231,
    .and32 130 126 129,
    .bit .ge 133 3357 3229,
    .and32 134 130 133,
    .bit .le 137 3357 3231,
    .and32 138 134 137,
    .bit .ge 141 3358 3229,
    .and32 142 138 141,
    .bit .le 145 3358 3231,
    .and32 146 142 145,
    .bit .ge 149 3359 3229,
    .and32 150 146 149,
    .bit .le 153 3359 3231,
    .and32 154 150 153,
    .bit .ge 157 3360 3229,
    .and32 158 154 157,
    .bit .le 161 3360 3231,
    .and32 162 158 161,
    .bit .ge 165 3361 3229,
    .and32 166 162 165,
    .bit .le 169 3361 3231,
    .and32 170 166 169,
    .bit .ge 173 3362 3229,
    .and32 174 170 173,
    .bit .le 177 3362 3231,
    .and32 178 174 177,
    .bit .ge 181 3363 3229,
    .and32 182 178 181,
    .bit .le 185 3363 3231,
    .and32 186 182 185,
    .bit .ge 189 3364 3229,
    .and32 190 186 189,
    .bit .le 193 3364 3231,
    .and32 194 190 193,
    .bit .ge 197 3365 3229,
    .and32 198 194 197,
    .bit .le 201 3365 3231,
    .and32 202 198 201,
    .bit .ge 205 3366 3229,
    .and32 206 202 205,
    .bit .le 209 3366 3231,
    .and32 210 206 209,
    .bit .ge 213 3367 3229,
    .and32 214 210 213,
    .bit .le 217 3367 3231,
    .and32 218 214 217,
    .immF 3301 13839561654909534208,
    .bit .ge 221 3368 3301,
    .and32 222 218 221,
    .bit .le 225 3368 3303,
    .and32 226 222 225,
    .bit .ge 229 3369 3301,
    .and32 230 226 229,
    .bit .le 233 3369 3303,
    .and32 234 230 233,
    .bit .ge 237 3370 3301,
    .and32 238 234 237,
    .bit .le 241 3370 3303,
    .and32 242 238 241,
    .bit .ge 245 3371 3301,
    .and32 246 242 245,
    .bit .le 249 3371 3303,
    .and32 250 246 249,
    .bit .ge 253 3372 3301,
    .and32 254 250 253,
    .bit .le 257 3372 3303,
    .and32 258 254 257,
    .bit .ge 261 3373 3301,
    .and32 262 258 261,
    .bit .le 265 3373 3303,
    .and32 266 262 265,
    .bit .ge 269 3374 3301,
    .and32 270 266 269,
    .bit .le 273 3374 3303,
    .and32 274 270 273,
    .bit .ge 277 3375 3301,
    .and32 278 274 277,
    .bit .le 281 3375 3303,
    .and32 282 278 281,
    .bit .ge 285 3376 3301,
    .and32 286 282 285,
    .bit .le 289 3376 3303,
    .and32 290 286 289,
    .bit .ge 293 3377 3301,
    .and32 294 290 293,
    .bit .le 297 3377 3303,
    .and32 298 294 297,
    .bit .ge 301 3378 3301,
    .and32 302 298 301,
    .bit .le 305 3378 3303,
    .and32 306 302 305,
    .bit .ge 309 3379 3301,
    .and32 310 306 309,
    .bit .le 313 3379 3303,
    .and32 314 310 313,
    .bit .ge 317 3349 3301,
    .and32 318 314 317,
    .bit .le 321 3349 3303,
    .and32 322 318 321,
    .bit .ge 325 3348 3301,
    .and32 326 322 325,
    .bit .le 329 3348 3303,
    .and32 330 326 329,
    .bit .ge 333 3347 3301,
    .and32 334 330 333,
    .bit .le 337 3347 3303,
    .and32 338 334 337,
    .bit .ge 341 3346 3301,
    .and32 342 338 341,
    .bit .le 345 3346 3303,
    .and32 346 342 345,
    .bit .ge 349 3345 3301,
    .and32 350 346 349,
    .bit .le 353 3345 3303,
    .and32 354 350 353,
    .bit .ge 357 3344 3301,
    .and32 358 354 357,
    .bit .le 361 3344 3303,
    .and32 374 358 361,
    .add32 372 372 1,
    .setpR .lt 3 372 8,
    .movF 3344 3415,
    .movF 3345 3414,
    .movF 3346 3413,
    .movF 3347 3412,
    .movF 3348 3411,
    .movF 3349 3410,
    .movF 3350 3409,
    .movF 3351 3408,
    .movF 3352 3407,
    .movF 3353 3406,
    .movF 3354 3405,
    .movF 3355 3404,
    .movF 3356 3403,
    .movF 3357 3402,
    .movF 3358 3401,
    .movF 3359 3400,
    .movF 3360 3399,
    .movF 3361 3398,
    .movF 3362 3397,
    .movF 3363 3396,
    .movF 3364 3395,
    .movF 3365 3394,
    .movF 3366 3393,
    .movF 3367 3392,
    .movF 3368 3391,
    .movF 3369 3390,
    .movF 3370 3389,
    .movF 3371 3388,
    .movF 3372 3387,
    .movF 3373 3386,
    .movF 3374 3385,
    .movF 3375 3384,
    .movF 3376 3383,
    .movF 3377 3382,
    .movF 3378 3381,
    .movF 3379 3380], .bra 3 3⟩,
  ⟨some 4, false, [
    .special 371 .tid,
    .special 370 .ntid,
    .special 369 .ctaid,
    .mad32 368 369 370 371,
    .param64 110 5,
    .param64 109 4,
    .cvta 60 109,
    .madw 62 368 320 60,
    .cvta 64 110,
    .madw 66 368 4 64,
    .stF 62 0 3409,
    .stF 62 8 3408,
    .stF 62 16 3407,
    .stF 62 24 3406,
    .stF 62 32 3405,
    .stF 62 40 3404,
    .stF 62 48 3403,
    .stF 62 56 3402,
    .stF 62 64 3401,
    .stF 62 72 3400,
    .stF 62 80 3399,
    .stF 62 88 3398,
    .stF 62 96 3397,
    .stF 62 104 3396,
    .stF 62 112 3395,
    .stF 62 120 3394,
    .stF 62 128 3393,
    .stF 62 136 3392,
    .stF 62 144 3391,
    .stF 62 152 3390,
    .stF 62 160 3389,
    .stF 62 168 3388,
    .stF 62 176 3387,
    .stF 62 184 3386,
    .stF 62 192 3385,
    .stF 62 200 3384,
    .stF 62 208 3383,
    .stF 62 216 3382,
    .stF 62 224 3381,
    .stF 62 232 3380,
    .stF 62 240 3410,
    .stF 62 248 3411,
    .stF 62 256 3412,
    .stF 62 264 3413,
    .stF 62 272 3414,
    .stF 62 280 3415,
    .stF 62 288 3416,
    .stF 62 296 3417,
    .stF 62 304 3418,
    .stF 62 312 3419,
    .st32 66 0 374], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 87, 115, 1046, 1047, 1048, 1049, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 0, 0, 40, 41, 42, 43, 44, 45, 46, 47, 57, 58, 59, 60, 0, 61, 62, 0, 63, 64, 0, 65, 66, 67, 68, 69, 70, 71, 72, 0, 73, 74, 87, 0, 1047, 1048, 1049, 0, 72, 0, 0, 0, 73, 0, 0, 74, 0, 75, 0, 76, 0, 77, 0, 78, 0, 79, 0, 0, 80, 0, 0, 81, 0, 82, 0, 0, 83, 0, 84, 0, 85, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 0, 114, 0, 116, 117, 118, 0, 119, 120, 121, 122, 123, 124, 0, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 0, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 0, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 50, 0, 51, 0, 52, 0, 53, 0, 54, 0, 55, 0, 56, 0, 57, 0, 58, 0, 59, 0, 60, 0, 61, 0, 62, 0, 63, 0, 64, 0, 65, 0, 66, 0, 67, 0, 68, 0, 69, 0, 70, 0, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(3368, (.val 18)), (208, (.val 40)), (3369, (.val 19)), (3370, (.val 20)), (3371, (.val 21)), (3372, (.val 22)), (3373, (.val 23)), (3374, (.val 24)), (3375, (.val 25)), (3376, (.val 26)), (3377, (.val 27)), (3378, (.val 28)), (3379, (.val 29)), (3349, (.val 30)), (268, (.val 87)), (3348, (.val 31)), (3347, (.val 32)), (3346, (.val 33)), (3345, (.val 34)), (3344, (.val 35)), (3350, (.val 0)), (3351, (.val 1)), (3356, (.val 6)), (3357, (.val 7)), (3362, (.val 12)), (3363, (.val 13)), (237, (.val 64)), (3353, (.val 3)), (3359, (.val 9)), (3365, (.val 15)), (243, (.val 66)), (3354, (.val 4)), (3360, (.val 10)), (3366, (.val 16)), (251, (.val 69)), (3352, (.val 2)), (3358, (.val 8)), (3364, (.val 14)), (259, (.val 72)), (265, (.val 74)), (3355, (.val 5)), (3361, (.val 11)), (3367, (.val 17)), (220, (.val 58)), (223, (.val 59)), (226, (.val 60)), (276, (.val 1049))], [(374, (.flg true 0)), (68, (.flg false 77366530088853397535981568)), (372, (.ctr 0)), (8, .TT)], []⟩,
  ⟨[(3409, (.val 0)), (3408, (.val 1)), (3407, (.val 2)), (3406, (.val 3)), (3405, (.val 4)), (3404, (.val 5)), (3403, (.val 6)), (3402, (.val 7)), (3401, (.val 8)), (3400, (.val 9)), (3399, (.val 10)), (3398, (.val 11)), (3397, (.val 12)), (3396, (.val 13)), (3395, (.val 14)), (3394, (.val 15)), (3393, (.val 16)), (3392, (.val 17)), (3391, (.val 18)), (3390, (.val 19)), (3389, (.val 20)), (3388, (.val 21)), (3387, (.val 22)), (3386, (.val 23)), (3385, (.val 24)), (3384, (.val 25)), (3383, (.val 26)), (3382, (.val 27)), (3381, (.val 28)), (3380, (.val 29)), (3410, (.val 30)), (3411, (.val 31)), (3412, (.val 32)), (3413, (.val 33)), (3414, (.val 34)), (3415, (.val 35)), (3416, (.val 36)), (3417, (.val 37)), (3418, (.val 38)), (3419, (.val 39))], [(374, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 s4 s5 s18 s19 s20 s21 s22 s23 u0 x75 x76 x77 x78 x79 x80 x125 x126 x157 x158 x159 x192 x193 x194 x227 x228 x229 x262 x263 x264 x297 x298 x299 x332 x333 x334 x367 x368 x399 x400 x401 x434 x435 x466 x467 x468 x501 x502 x533 x534 x541 x542 x543 x544 x545 x579 x603 x604 x628 x629 x653 x654 x655 x656 x657 x660 x663 x666 x669 x672 x696 x697 x721 x722 x746 x747 x771 x772 x773 x774 x775 x776 x800 x801 x825 x826 x827 x828 x829 x830 x854 x855 x879 x880 x881 x882 x883 x884 x885 x886 x910 x911 x912 x913 x914 x915 x916 x917 x918 x919 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex75 : x75 = (s18 * u0))
    (ex76 : x76 = (s19 * u0))
    (ex77 : x77 = (s20 * u0))
    (ex78 : x78 = (s21 * u0))
    (ex79 : x79 = (s22 * u0))
    (ex80 : x80 = (s23 * u0))
    (ex126 : x126 = (-x125))
    (ex158 : x158 = (x125 + x157))
    (ex159 : x159 = (-x157))
    (ex193 : x193 = (x158 + x192))
    (ex194 : x194 = (-x192))
    (ex228 : x228 = (x126 + x227))
    (ex229 : x229 = (x159 - x227))
    (ex263 : x263 = (x193 + x262))
    (ex264 : x264 = (-x262))
    (ex298 : x298 = (x228 + x297))
    (ex299 : x299 = (x264 - x297))
    (ex333 : x333 = (x298 + x332))
    (ex334 : x334 = (x194 - x332))
    (ex368 : x368 = (x333 + x367))
    (ex400 : x400 = (x299 + x399))
    (ex401 : x401 = (x334 - x399))
    (ex435 : x435 = (x400 + x434))
    (ex467 : x467 = (x229 + x466))
    (ex468 : x468 = (x401 - x466))
    (ex502 : x502 = (x467 + x501))
    (ex534 : x534 = (x468 + x533))
    (ex541 : x541 = (x75 + x263))
    (ex542 : x542 = (x76 + x368))
    (ex543 : x543 = (x77 + x435))
    (ex544 : x544 = (x78 + x502))
    (ex545 : x545 = (x79 + x534))
    (ex604 : x604 = (x579 + x603))
    (ex629 : x629 = (x604 + x628))
    (ex654 : x654 = (x629 + x653))
    (ex655 : x655 = (x541 + x654))
    (ex656 : x656 = (s0 + x655))
    (ex657 : x657 = (-x367))
    (ex660 : x660 = (x657 - x434))
    (ex663 : x663 = (x660 - x501))
    (ex666 : x666 = (x663 - x533))
    (ex669 : x669 = (x80 + x666))
    (ex672 : x672 = (-x579))
    (ex697 : x697 = (x672 + x696))
    (ex722 : x722 = (x697 + x721))
    (ex747 : x747 = (x722 + x746))
    (ex772 : x772 = (x747 + x771))
    (ex773 : x773 = (x542 + x772))
    (ex774 : x774 = (s1 + x773))
    (ex775 : x775 = (-x653))
    (ex776 : x776 = (x775 - x721))
    (ex801 : x801 = (x776 + x800))
    (ex826 : x826 = (x801 + x825))
    (ex827 : x827 = (x543 + x826))
    (ex828 : x828 = (s2 + x827))
    (ex829 : x829 = (-x603))
    (ex830 : x830 = (x829 - x696))
    (ex855 : x855 = (x830 + x854))
    (ex880 : x880 = (x855 + x879))
    (ex881 : x881 = (x544 + x880))
    (ex882 : x882 = (s3 + x881))
    (ex883 : x883 = (-x628))
    (ex884 : x884 = (x883 - x746))
    (ex885 : x885 = (x884 - x800))
    (ex886 : x886 = (x885 - x854))
    (ex911 : x911 = (x886 + x910))
    (ex912 : x912 = (x545 + x911))
    (ex913 : x913 = (s4 + x912))
    (ex914 : x914 = (-x771))
    (ex915 : x915 = (x914 - x825))
    (ex916 : x916 = (x915 - x879))
    (ex917 : x917 = (x916 - x910))
    (ex918 : x918 = (x669 + x917))
    (ex919 : x919 = (s5 + x918))
    (ey0 : y0 = (x656 + x774))
    (ey1 : y1 = (x828 + y0))
    (ey2 : y2 = (x882 + y1))
    (ey3 : y3 = (x913 + y2))
    (ey4 : y4 = (x919 + y3))
    (ey5 : y5 = (s0 + s1))
    (ey6 : y6 = (s2 + y5))
    (ey7 : y7 = (s3 + y6))
    (ey8 : y8 = (s4 + y7))
    (ey9 : y9 = (s5 + y8))
    (ey10 : y10 = (y4 - y9))
    (ey11 : y11 = (s18 + s19))
    (ey12 : y12 = (s20 + y11))
    (ey13 : y13 = (s21 + y12))
    (ey14 : y14 = (s22 + y13))
    (ey15 : y15 = (s23 + y14))
    (ey16 : y16 = (u0 * y15))
    : y10 = y16 := by
  linear_combination (-1) * ey16 + (-u0) * ey15 + (-u0) * ey14 + (-u0) * ey13 + (-u0) * ey12 + (-u0) * ey11 + ey10 + (-1) * ey9 + (-1) * ey8 + (-1) * ey7 + (-1) * ey6 + (-1) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex919 + ex918 + ex917 + ex916 + ex915 + ex914 + ex913 + ex912 + ex911 + ex886 + ex885 + ex884 + ex883 + ex882 + ex881 + ex880 + ex855 + ex830 + ex829 + ex828 + ex827 + ex826 + ex801 + ex776 + ex775 + ex774 + ex773 + ex772 + ex747 + ex722 + ex697 + ex672 + ex669 + ex666 + ex663 + ex660 + ex657 + ex656 + ex655 + ex654 + ex629 + ex604 + ex545 + ex544 + ex543 + ex542 + ex541 + ex534 + ex502 + ex468 + ex467 + ex435 + ex401 + ex400 + ex368 + ex334 + ex333 + ex299 + ex298 + ex264 + ex263 + ex229 + ex228 + ex194 + ex193 + ex159 + ex158 + ex126 + ex80 + ex79 + ex78 + ex77 + ex76 + ex75

/-- displacement balance x -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 5) + ((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1)))))) - ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 0) + (s 1))))))) = ((u 0) * ((s 23) + ((s 22) + ((s 21) + ((s 20) + ((s 18) + (s 19)))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 40 rfl rfl), ← (Graph.state wf s u 23 rfl), ← (Graph.state wf s u 22 rfl), ← (Graph.state wf s u 21 rfl), ← (Graph.state wf s u 20 rfl), ← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 19 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 40) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 125) (g.valR s u 126) (g.valR s u 157) (g.valR s u 158) (g.valR s u 159) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 262) (g.valR s u 263) (g.valR s u 264) (g.valR s u 297) (g.valR s u 298) (g.valR s u 299) (g.valR s u 332) (g.valR s u 333) (g.valR s u 334) (g.valR s u 367) (g.valR s u 368) (g.valR s u 399) (g.valR s u 400) (g.valR s u 401) (g.valR s u 434) (g.valR s u 435) (g.valR s u 466) (g.valR s u 467) (g.valR s u 468) (g.valR s u 501) (g.valR s u 502) (g.valR s u 533) (g.valR s u 534) (g.valR s u 541) (g.valR s u 542) (g.valR s u 543) (g.valR s u 544) (g.valR s u 545) (g.valR s u 579) (g.valR s u 603) (g.valR s u 604) (g.valR s u 628) (g.valR s u 629) (g.valR s u 653) (g.valR s u 654) (g.valR s u 655) (g.valR s u 656) (g.valR s u 657) (g.valR s u 660) (g.valR s u 663) (g.valR s u 666) (g.valR s u 669) (g.valR s u 672) (g.valR s u 696) (g.valR s u 697) (g.valR s u 721) (g.valR s u 722) (g.valR s u 746) (g.valR s u 747) (g.valR s u 771) (g.valR s u 772) (g.valR s u 773) (g.valR s u 774) (g.valR s u 775) (g.valR s u 776) (g.valR s u 800) (g.valR s u 801) (g.valR s u 825) (g.valR s u 826) (g.valR s u 827) (g.valR s u 828) (g.valR s u 829) (g.valR s u 830) (g.valR s u 854) (g.valR s u 855) (g.valR s u 879) (g.valR s u 880) (g.valR s u 881) (g.valR s u 882) (g.valR s u 883) (g.valR s u 884) (g.valR s u 885) (g.valR s u 886) (g.valR s u 910) (g.valR s u 911) (g.valR s u 912) (g.valR s u 913) (g.valR s u 914) (g.valR s u 915) (g.valR s u 916) (g.valR s u 917) (g.valR s u 918) (g.valR s u 919) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 28 75 (.bin .mul 18 40) rfl rfl) (Graph.row wf s u 29 76 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 30 77 (.bin .mul 20 40) rfl rfl) (Graph.row wf s u 31 78 (.bin .mul 21 40) rfl rfl) (Graph.row wf s u 32 79 (.bin .mul 22 40) rfl rfl) (Graph.row wf s u 33 80 (.bin .mul 23 40) rfl rfl) (Graph.row wf s u 79 126 (.una .neg 125) rfl rfl) (Graph.row wf s u 111 158 (.bin .add 125 157) rfl rfl) (Graph.row wf s u 112 159 (.una .neg 157) rfl rfl) (Graph.row wf s u 146 193 (.bin .add 158 192) rfl rfl) (Graph.row wf s u 147 194 (.una .neg 192) rfl rfl) (Graph.row wf s u 181 228 (.bin .add 126 227) rfl rfl) (Graph.row wf s u 182 229 (.bin .sub 159 227) rfl rfl) (Graph.row wf s u 216 263 (.bin .add 193 262) rfl rfl) (Graph.row wf s u 217 264 (.una .neg 262) rfl rfl) (Graph.row wf s u 251 298 (.bin .add 228 297) rfl rfl) (Graph.row wf s u 252 299 (.bin .sub 264 297) rfl rfl) (Graph.row wf s u 286 333 (.bin .add 298 332) rfl rfl) (Graph.row wf s u 287 334 (.bin .sub 194 332) rfl rfl) (Graph.row wf s u 321 368 (.bin .add 333 367) rfl rfl) (Graph.row wf s u 353 400 (.bin .add 299 399) rfl rfl) (Graph.row wf s u 354 401 (.bin .sub 334 399) rfl rfl) (Graph.row wf s u 388 435 (.bin .add 400 434) rfl rfl) (Graph.row wf s u 420 467 (.bin .add 229 466) rfl rfl) (Graph.row wf s u 421 468 (.bin .sub 401 466) rfl rfl) (Graph.row wf s u 455 502 (.bin .add 467 501) rfl rfl) (Graph.row wf s u 487 534 (.bin .add 468 533) rfl rfl) (Graph.row wf s u 494 541 (.bin .add 75 263) rfl rfl) (Graph.row wf s u 495 542 (.bin .add 76 368) rfl rfl) (Graph.row wf s u 496 543 (.bin .add 77 435) rfl rfl) (Graph.row wf s u 497 544 (.bin .add 78 502) rfl rfl) (Graph.row wf s u 498 545 (.bin .add 79 534) rfl rfl) (Graph.row wf s u 557 604 (.bin .add 579 603) rfl rfl) (Graph.row wf s u 582 629 (.bin .add 604 628) rfl rfl) (Graph.row wf s u 607 654 (.bin .add 629 653) rfl rfl) (Graph.row wf s u 608 655 (.bin .add 541 654) rfl rfl) (Graph.row wf s u 609 656 (.bin .add 0 655) rfl rfl) (Graph.row wf s u 610 657 (.una .neg 367) rfl rfl) (Graph.row wf s u 613 660 (.bin .sub 657 434) rfl rfl) (Graph.row wf s u 616 663 (.bin .sub 660 501) rfl rfl) (Graph.row wf s u 619 666 (.bin .sub 663 533) rfl rfl) (Graph.row wf s u 622 669 (.bin .add 80 666) rfl rfl) (Graph.row wf s u 625 672 (.una .neg 579) rfl rfl) (Graph.row wf s u 650 697 (.bin .add 672 696) rfl rfl) (Graph.row wf s u 675 722 (.bin .add 697 721) rfl rfl) (Graph.row wf s u 700 747 (.bin .add 722 746) rfl rfl) (Graph.row wf s u 725 772 (.bin .add 747 771) rfl rfl) (Graph.row wf s u 726 773 (.bin .add 542 772) rfl rfl) (Graph.row wf s u 727 774 (.bin .add 1 773) rfl rfl) (Graph.row wf s u 728 775 (.una .neg 653) rfl rfl) (Graph.row wf s u 729 776 (.bin .sub 775 721) rfl rfl) (Graph.row wf s u 754 801 (.bin .add 776 800) rfl rfl) (Graph.row wf s u 779 826 (.bin .add 801 825) rfl rfl) (Graph.row wf s u 780 827 (.bin .add 543 826) rfl rfl) (Graph.row wf s u 781 828 (.bin .add 2 827) rfl rfl) (Graph.row wf s u 782 829 (.una .neg 603) rfl rfl) (Graph.row wf s u 783 830 (.bin .sub 829 696) rfl rfl) (Graph.row wf s u 808 855 (.bin .add 830 854) rfl rfl) (Graph.row wf s u 833 880 (.bin .add 855 879) rfl rfl) (Graph.row wf s u 834 881 (.bin .add 544 880) rfl rfl) (Graph.row wf s u 835 882 (.bin .add 3 881) rfl rfl) (Graph.row wf s u 836 883 (.una .neg 628) rfl rfl) (Graph.row wf s u 837 884 (.bin .sub 883 746) rfl rfl) (Graph.row wf s u 838 885 (.bin .sub 884 800) rfl rfl) (Graph.row wf s u 839 886 (.bin .sub 885 854) rfl rfl) (Graph.row wf s u 864 911 (.bin .add 886 910) rfl rfl) (Graph.row wf s u 865 912 (.bin .add 545 911) rfl rfl) (Graph.row wf s u 866 913 (.bin .add 4 912) rfl rfl) (Graph.row wf s u 867 914 (.una .neg 771) rfl rfl) (Graph.row wf s u 868 915 (.bin .sub 914 825) rfl rfl) (Graph.row wf s u 869 916 (.bin .sub 915 879) rfl rfl) (Graph.row wf s u 870 917 (.bin .sub 916 910) rfl rfl) (Graph.row wf s u 871 918 (.bin .add 669 917) rfl rfl) (Graph.row wf s u 872 919 (.bin .add 5 918) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s18 s19 s20 s21 s22 s23 u0 u6 x75 x76 x77 x78 x79 x80 x125 x126 x157 x158 x159 x192 x193 x194 x227 x228 x229 x262 x263 x264 x297 x298 x299 x332 x333 x334 x367 x368 x399 x400 x401 x434 x435 x466 x467 x468 x501 x502 x533 x534 x541 x542 x543 x544 x545 x579 x603 x604 x628 x629 x653 x654 x655 x657 x660 x663 x666 x669 x672 x696 x697 x721 x722 x746 x747 x771 x772 x773 x775 x776 x800 x801 x825 x826 x827 x829 x830 x854 x855 x879 x880 x881 x883 x884 x885 x886 x910 x911 x912 x914 x915 x916 x917 x918 x1046 x1047 x1048 x1049 x1050 x1051 x1052 x1053 x1054 x1055 x1071 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex75 : x75 = (s18 * u0))
    (ex76 : x76 = (s19 * u0))
    (ex77 : x77 = (s20 * u0))
    (ex78 : x78 = (s21 * u0))
    (ex79 : x79 = (s22 * u0))
    (ex80 : x80 = (s23 * u0))
    (ex126 : x126 = (-x125))
    (ex158 : x158 = (x125 + x157))
    (ex159 : x159 = (-x157))
    (ex193 : x193 = (x158 + x192))
    (ex194 : x194 = (-x192))
    (ex228 : x228 = (x126 + x227))
    (ex229 : x229 = (x159 - x227))
    (ex263 : x263 = (x193 + x262))
    (ex264 : x264 = (-x262))
    (ex298 : x298 = (x228 + x297))
    (ex299 : x299 = (x264 - x297))
    (ex333 : x333 = (x298 + x332))
    (ex334 : x334 = (x194 - x332))
    (ex368 : x368 = (x333 + x367))
    (ex400 : x400 = (x299 + x399))
    (ex401 : x401 = (x334 - x399))
    (ex435 : x435 = (x400 + x434))
    (ex467 : x467 = (x229 + x466))
    (ex468 : x468 = (x401 - x466))
    (ex502 : x502 = (x467 + x501))
    (ex534 : x534 = (x468 + x533))
    (ex541 : x541 = (x75 + x263))
    (ex542 : x542 = (x76 + x368))
    (ex543 : x543 = (x77 + x435))
    (ex544 : x544 = (x78 + x502))
    (ex545 : x545 = (x79 + x534))
    (ex604 : x604 = (x579 + x603))
    (ex629 : x629 = (x604 + x628))
    (ex654 : x654 = (x629 + x653))
    (ex655 : x655 = (x541 + x654))
    (ex657 : x657 = (-x367))
    (ex660 : x660 = (x657 - x434))
    (ex663 : x663 = (x660 - x501))
    (ex666 : x666 = (x663 - x533))
    (ex669 : x669 = (x80 + x666))
    (ex672 : x672 = (-x579))
    (ex697 : x697 = (x672 + x696))
    (ex722 : x722 = (x697 + x721))
    (ex747 : x747 = (x722 + x746))
    (ex772 : x772 = (x747 + x771))
    (ex773 : x773 = (x542 + x772))
    (ex775 : x775 = (-x653))
    (ex776 : x776 = (x775 - x721))
    (ex801 : x801 = (x776 + x800))
    (ex826 : x826 = (x801 + x825))
    (ex827 : x827 = (x543 + x826))
    (ex829 : x829 = (-x603))
    (ex830 : x830 = (x829 - x696))
    (ex855 : x855 = (x830 + x854))
    (ex880 : x880 = (x855 + x879))
    (ex881 : x881 = (x544 + x880))
    (ex883 : x883 = (-x628))
    (ex884 : x884 = (x883 - x746))
    (ex885 : x885 = (x884 - x800))
    (ex886 : x886 = (x885 - x854))
    (ex911 : x911 = (x886 + x910))
    (ex912 : x912 = (x545 + x911))
    (ex914 : x914 = (-x771))
    (ex915 : x915 = (x914 - x825))
    (ex916 : x916 = (x915 - x879))
    (ex917 : x917 = (x916 - x910))
    (ex918 : x918 = (x669 + x917))
    (ex1046 : x1046 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex1047 : x1047 = (x1046 - u6))
    (ex1048 : x1048 = u0⁻¹)
    (ex1049 : x1049 = (x1047 * x1048))
    (ex1050 : x1050 = (x655 * x1049))
    (ex1051 : x1051 = (x773 * x1049))
    (ex1052 : x1052 = (x827 * x1049))
    (ex1053 : x1053 = (x881 * x1049))
    (ex1054 : x1054 = (x912 * x1049))
    (ex1055 : x1055 = (x918 * x1049))
    (ex1071 : x1071 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g72 : x1071 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x1050 + x1051))
    (ey1 : y1 = (x1052 + y0))
    (ey2 : y2 = (x1053 + y1))
    (ey3 : y3 = (x1054 + y2))
    (ey4 : y4 = (x1055 + y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y5 - u6))
    (ey7 : y7 = (s18 + s19))
    (ey8 : y8 = (s20 + y7))
    (ey9 : y9 = (s21 + y8))
    (ey10 : y10 = (s22 + y9))
    (ey11 : y11 = (s23 + y10))
    (ey12 : y12 = (y6 * y11))
    : y4 = y12 := by
  have bd0 : (1/32:ℝ) ≤ u0 := by linear_combination g72 - ex1071
  have bd1 : 0 < (1/32:ℝ) := by norm_num
  have bd2 : 0 < u0 := lt_of_lt_of_le bd1 bd0
  have bd3 : u0 * x1048 = 1 := by rw [ex1048]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex1046 ey5
  linear_combination (-1) * ey12 + (-y6) * ey11 + (-y6) * ey10 + (-y6) * ey9 + (-y6) * ey8 + (-y6) * ey7 + (-s18 - s19 - s20 - s21 - s22 - s23) * ey6 + (-s18 - s19 - s20 - s21 - s22 - s23) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex1055 + ex1054 + ex1053 + ex1052 + ex1051 + ex1050 + (x655 + x773 + x827 + x881 + x912 + x918) * ex1049 + (x1048*x655 + x1048*x773 + x1048*x827 + x1048*x881 + x1048*x912 + x1048*x918) * ex1047 + (x1048*x655 + x1048*x773 + x1048*x827 + x1048*x881 + x1048*x912 + x1048*x918) * ex1046 + (-u6*x1048 + x1048) * ex918 + (-u6*x1048 + x1048) * ex917 + (-u6*x1048 + x1048) * ex916 + (-u6*x1048 + x1048) * ex915 + (-u6*x1048 + x1048) * ex914 + (-u6*x1048 + x1048) * ex912 + (-u6*x1048 + x1048) * ex911 + (-u6*x1048 + x1048) * ex886 + (-u6*x1048 + x1048) * ex885 + (-u6*x1048 + x1048) * ex884 + (-u6*x1048 + x1048) * ex883 + (-u6*x1048 + x1048) * ex881 + (-u6*x1048 + x1048) * ex880 + (-u6*x1048 + x1048) * ex855 + (-u6*x1048 + x1048) * ex830 + (-u6*x1048 + x1048) * ex829 + (-u6*x1048 + x1048) * ex827 + (-u6*x1048 + x1048) * ex826 + (-u6*x1048 + x1048) * ex801 + (-u6*x1048 + x1048) * ex776 + (-u6*x1048 + x1048) * ex775 + (-u6*x1048 + x1048) * ex773 + (-u6*x1048 + x1048) * ex772 + (-u6*x1048 + x1048) * ex747 + (-u6*x1048 + x1048) * ex722 + (-u6*x1048 + x1048) * ex697 + (-u6*x1048 + x1048) * ex672 + (-u6*x1048 + x1048) * ex669 + (-u6*x1048 + x1048) * ex666 + (-u6*x1048 + x1048) * ex663 + (-u6*x1048 + x1048) * ex660 + (-u6*x1048 + x1048) * ex657 + (-u6*x1048 + x1048) * ex655 + (-u6*x1048 + x1048) * ex654 + (-u6*x1048 + x1048) * ex629 + (-u6*x1048 + x1048) * ex604 + (-u6*x1048 + x1048) * ex545 + (-u6*x1048 + x1048) * ex544 + (-u6*x1048 + x1048) * ex543 + (-u6*x1048 + x1048) * ex542 + (-u6*x1048 + x1048) * ex541 + (-u6*x1048 + x1048) * ex534 + (-u6*x1048 + x1048) * ex502 + (-u6*x1048 + x1048) * ex468 + (-u6*x1048 + x1048) * ex467 + (-u6*x1048 + x1048) * ex435 + (-u6*x1048 + x1048) * ex401 + (-u6*x1048 + x1048) * ex400 + (-u6*x1048 + x1048) * ex368 + (-u6*x1048 + x1048) * ex334 + (-u6*x1048 + x1048) * ex333 + (-u6*x1048 + x1048) * ex299 + (-u6*x1048 + x1048) * ex298 + (-u6*x1048 + x1048) * ex264 + (-u6*x1048 + x1048) * ex263 + (-u6*x1048 + x1048) * ex229 + (-u6*x1048 + x1048) * ex228 + (-u6*x1048 + x1048) * ex194 + (-u6*x1048 + x1048) * ex193 + (-u6*x1048 + x1048) * ex159 + (-u6*x1048 + x1048) * ex158 + (-u6*x1048 + x1048) * ex126 + (-u6*x1048 + x1048) * ex80 + (s18 - s18*u6 + s19 - s19*u6 + s20 - s20*u6 + s21 - s21*u6 + s22 - s22*u6 + s23 - s23*u6) * bd3 + (-u6*x1048 + x1048) * ex79 + (-u6*x1048 + x1048) * ex78 + (-u6*x1048 + x1048) * ex77 + (-u6*x1048 + x1048) * ex76 + (-u6*x1048 + x1048) * ex75

/-- damped momentum balance x -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 23) + ((n 22) + ((n 21) + ((n 20) + ((n 18) + (n 19)))))) = (((1:ℝ) - (u 6)) * ((s 23) + ((s 22) + ((s 21) + ((s 20) + ((s 18) + (s 19)))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 6 46 rfl rfl), ← (Graph.state wf s u 23 rfl), ← (Graph.state wf s u 22 rfl), ← (Graph.state wf s u 21 rfl), ← (Graph.state wf s u 20 rfl), ← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 19 rfl)]
  exact core1 (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 40) (g.valR s u 46) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 125) (g.valR s u 126) (g.valR s u 157) (g.valR s u 158) (g.valR s u 159) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 262) (g.valR s u 263) (g.valR s u 264) (g.valR s u 297) (g.valR s u 298) (g.valR s u 299) (g.valR s u 332) (g.valR s u 333) (g.valR s u 334) (g.valR s u 367) (g.valR s u 368) (g.valR s u 399) (g.valR s u 400) (g.valR s u 401) (g.valR s u 434) (g.valR s u 435) (g.valR s u 466) (g.valR s u 467) (g.valR s u 468) (g.valR s u 501) (g.valR s u 502) (g.valR s u 533) (g.valR s u 534) (g.valR s u 541) (g.valR s u 542) (g.valR s u 543) (g.valR s u 544) (g.valR s u 545) (g.valR s u 579) (g.valR s u 603) (g.valR s u 604) (g.valR s u 628) (g.valR s u 629) (g.valR s u 653) (g.valR s u 654) (g.valR s u 655) (g.valR s u 657) (g.valR s u 660) (g.valR s u 663) (g.valR s u 666) (g.valR s u 669) (g.valR s u 672) (g.valR s u 696) (g.valR s u 697) (g.valR s u 721) (g.valR s u 722) (g.valR s u 746) (g.valR s u 747) (g.valR s u 771) (g.valR s u 772) (g.valR s u 773) (g.valR s u 775) (g.valR s u 776) (g.valR s u 800) (g.valR s u 801) (g.valR s u 825) (g.valR s u 826) (g.valR s u 827) (g.valR s u 829) (g.valR s u 830) (g.valR s u 854) (g.valR s u 855) (g.valR s u 879) (g.valR s u 880) (g.valR s u 881) (g.valR s u 883) (g.valR s u 884) (g.valR s u 885) (g.valR s u 886) (g.valR s u 910) (g.valR s u 911) (g.valR s u 912) (g.valR s u 914) (g.valR s u 915) (g.valR s u 916) (g.valR s u 917) (g.valR s u 918) (g.valR s u 1046) (g.valR s u 1047) (g.valR s u 1048) (g.valR s u 1049) (g.valR s u 1050) (g.valR s u 1051) (g.valR s u 1052) (g.valR s u 1053) (g.valR s u 1054) (g.valR s u 1055) (g.valR s u 1071) _ _ _ _ _ (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 28 75 (.bin .mul 18 40) rfl rfl) (Graph.row wf s u 29 76 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 30 77 (.bin .mul 20 40) rfl rfl) (Graph.row wf s u 31 78 (.bin .mul 21 40) rfl rfl) (Graph.row wf s u 32 79 (.bin .mul 22 40) rfl rfl) (Graph.row wf s u 33 80 (.bin .mul 23 40) rfl rfl) (Graph.row wf s u 79 126 (.una .neg 125) rfl rfl) (Graph.row wf s u 111 158 (.bin .add 125 157) rfl rfl) (Graph.row wf s u 112 159 (.una .neg 157) rfl rfl) (Graph.row wf s u 146 193 (.bin .add 158 192) rfl rfl) (Graph.row wf s u 147 194 (.una .neg 192) rfl rfl) (Graph.row wf s u 181 228 (.bin .add 126 227) rfl rfl) (Graph.row wf s u 182 229 (.bin .sub 159 227) rfl rfl) (Graph.row wf s u 216 263 (.bin .add 193 262) rfl rfl) (Graph.row wf s u 217 264 (.una .neg 262) rfl rfl) (Graph.row wf s u 251 298 (.bin .add 228 297) rfl rfl) (Graph.row wf s u 252 299 (.bin .sub 264 297) rfl rfl) (Graph.row wf s u 286 333 (.bin .add 298 332) rfl rfl) (Graph.row wf s u 287 334 (.bin .sub 194 332) rfl rfl) (Graph.row wf s u 321 368 (.bin .add 333 367) rfl rfl) (Graph.row wf s u 353 400 (.bin .add 299 399) rfl rfl) (Graph.row wf s u 354 401 (.bin .sub 334 399) rfl rfl) (Graph.row wf s u 388 435 (.bin .add 400 434) rfl rfl) (Graph.row wf s u 420 467 (.bin .add 229 466) rfl rfl) (Graph.row wf s u 421 468 (.bin .sub 401 466) rfl rfl) (Graph.row wf s u 455 502 (.bin .add 467 501) rfl rfl) (Graph.row wf s u 487 534 (.bin .add 468 533) rfl rfl) (Graph.row wf s u 494 541 (.bin .add 75 263) rfl rfl) (Graph.row wf s u 495 542 (.bin .add 76 368) rfl rfl) (Graph.row wf s u 496 543 (.bin .add 77 435) rfl rfl) (Graph.row wf s u 497 544 (.bin .add 78 502) rfl rfl) (Graph.row wf s u 498 545 (.bin .add 79 534) rfl rfl) (Graph.row wf s u 557 604 (.bin .add 579 603) rfl rfl) (Graph.row wf s u 582 629 (.bin .add 604 628) rfl rfl) (Graph.row wf s u 607 654 (.bin .add 629 653) rfl rfl) (Graph.row wf s u 608 655 (.bin .add 541 654) rfl rfl) (Graph.row wf s u 610 657 (.una .neg 367) rfl rfl) (Graph.row wf s u 613 660 (.bin .sub 657 434) rfl rfl) (Graph.row wf s u 616 663 (.bin .sub 660 501) rfl rfl) (Graph.row wf s u 619 666 (.bin .sub 663 533) rfl rfl) (Graph.row wf s u 622 669 (.bin .add 80 666) rfl rfl) (Graph.row wf s u 625 672 (.una .neg 579) rfl rfl) (Graph.row wf s u 650 697 (.bin .add 672 696) rfl rfl) (Graph.row wf s u 675 722 (.bin .add 697 721) rfl rfl) (Graph.row wf s u 700 747 (.bin .add 722 746) rfl rfl) (Graph.row wf s u 725 772 (.bin .add 747 771) rfl rfl) (Graph.row wf s u 726 773 (.bin .add 542 772) rfl rfl) (Graph.row wf s u 728 775 (.una .neg 653) rfl rfl) (Graph.row wf s u 729 776 (.bin .sub 775 721) rfl rfl) (Graph.row wf s u 754 801 (.bin .add 776 800) rfl rfl) (Graph.row wf s u 779 826 (.bin .add 801 825) rfl rfl) (Graph.row wf s u 780 827 (.bin .add 543 826) rfl rfl) (Graph.row wf s u 782 829 (.una .neg 603) rfl rfl) (Graph.row wf s u 783 830 (.bin .sub 829 696) rfl rfl) (Graph.row wf s u 808 855 (.bin .add 830 854) rfl rfl) (Graph.row wf s u 833 880 (.bin .add 855 879) rfl rfl) (Graph.row wf s u 834 881 (.bin .add 544 880) rfl rfl) (Graph.row wf s u 836 883 (.una .neg 628) rfl rfl) (Graph.row wf s u 837 884 (.bin .sub 883 746) rfl rfl) (Graph.row wf s u 838 885 (.bin .sub 884 800) rfl rfl) (Graph.row wf s u 839 886 (.bin .sub 885 854) rfl rfl) (Graph.row wf s u 864 911 (.bin .add 886 910) rfl rfl) (Graph.row wf s u 865 912 (.bin .add 545 911) rfl rfl) (Graph.row wf s u 867 914 (.una .neg 771) rfl rfl) (Graph.row wf s u 868 915 (.bin .sub 914 825) rfl rfl) (Graph.row wf s u 869 916 (.bin .sub 915 879) rfl rfl) (Graph.row wf s u 870 917 (.bin .sub 916 910) rfl rfl) (Graph.row wf s u 871 918 (.bin .add 669 917) rfl rfl) (Graph.row wf s u 999 1046 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1000 1047 (.bin .sub 1046 46) rfl rfl) (Graph.row wf s u 1001 1048 (.una .rcp 40) rfl rfl) (Graph.row wf s u 1002 1049 (.bin .mul 1047 1048) rfl rfl) (Graph.row wf s u 1003 1050 (.bin .mul 655 1049) rfl rfl) (Graph.row wf s u 1004 1051 (.bin .mul 773 1049) rfl rfl) (Graph.row wf s u 1005 1052 (.bin .mul 827 1049) rfl rfl) (Graph.row wf s u 1006 1053 (.bin .mul 881 1049) rfl rfl) (Graph.row wf s u 1007 1054 (.bin .mul 912 1049) rfl rfl) (Graph.row wf s u 1008 1055 (.bin .mul 918 1049) rfl rfl) (Graph.row wf s u 1024 1071 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 72 ⟨.ge, 40, 1071⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s6 s7 s8 s9 s10 s11 s24 s25 s26 s27 s28 s29 u0 x81 x82 x83 x84 x85 x86 x128 x129 x161 x162 x163 x196 x197 x198 x231 x232 x233 x266 x267 x268 x301 x302 x303 x336 x337 x338 x370 x371 x403 x404 x405 x437 x438 x470 x471 x472 x504 x505 x536 x537 x546 x547 x548 x549 x550 x658 x661 x664 x667 x670 x921 x923 x924 x926 x927 x929 x930 x931 x932 x933 x935 x936 x938 x939 x941 x942 x944 x945 x946 x947 x948 x949 x951 x952 x954 x955 x956 x957 x958 x959 x961 x962 x964 x965 x966 x967 x968 x969 x970 x971 x973 x974 x975 x976 x977 x978 x979 x980 x981 x982 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex81 : x81 = (s24 * u0))
    (ex82 : x82 = (s25 * u0))
    (ex83 : x83 = (s26 * u0))
    (ex84 : x84 = (s27 * u0))
    (ex85 : x85 = (s28 * u0))
    (ex86 : x86 = (s29 * u0))
    (ex129 : x129 = (-x128))
    (ex162 : x162 = (x128 + x161))
    (ex163 : x163 = (-x161))
    (ex197 : x197 = (x162 + x196))
    (ex198 : x198 = (-x196))
    (ex232 : x232 = (x129 + x231))
    (ex233 : x233 = (x163 - x231))
    (ex267 : x267 = (x197 + x266))
    (ex268 : x268 = (-x266))
    (ex302 : x302 = (x232 + x301))
    (ex303 : x303 = (x268 - x301))
    (ex337 : x337 = (x302 + x336))
    (ex338 : x338 = (x198 - x336))
    (ex371 : x371 = (x337 + x370))
    (ex404 : x404 = (x303 + x403))
    (ex405 : x405 = (x338 - x403))
    (ex438 : x438 = (x404 + x437))
    (ex471 : x471 = (x233 + x470))
    (ex472 : x472 = (x405 - x470))
    (ex505 : x505 = (x471 + x504))
    (ex537 : x537 = (x472 + x536))
    (ex546 : x546 = (x81 + x267))
    (ex547 : x547 = (x82 + x371))
    (ex548 : x548 = (x83 + x438))
    (ex549 : x549 = (x84 + x505))
    (ex550 : x550 = (x85 + x537))
    (ex658 : x658 = (-x370))
    (ex661 : x661 = (x658 - x437))
    (ex664 : x664 = (x661 - x504))
    (ex667 : x667 = (x664 - x536))
    (ex670 : x670 = (x86 + x667))
    (ex924 : x924 = (x921 + x923))
    (ex927 : x927 = (x924 + x926))
    (ex930 : x930 = (x927 + x929))
    (ex931 : x931 = (x546 + x930))
    (ex932 : x932 = (s6 + x931))
    (ex933 : x933 = (-x921))
    (ex936 : x936 = (x933 + x935))
    (ex939 : x939 = (x936 + x938))
    (ex942 : x942 = (x939 + x941))
    (ex945 : x945 = (x942 + x944))
    (ex946 : x946 = (x547 + x945))
    (ex947 : x947 = (s7 + x946))
    (ex948 : x948 = (-x929))
    (ex949 : x949 = (x948 - x938))
    (ex952 : x952 = (x949 + x951))
    (ex955 : x955 = (x952 + x954))
    (ex956 : x956 = (x548 + x955))
    (ex957 : x957 = (s8 + x956))
    (ex958 : x958 = (-x923))
    (ex959 : x959 = (x958 - x935))
    (ex962 : x962 = (x959 + x961))
    (ex965 : x965 = (x962 + x964))
    (ex966 : x966 = (x549 + x965))
    (ex967 : x967 = (s9 + x966))
    (ex968 : x968 = (-x926))
    (ex969 : x969 = (x968 - x941))
    (ex970 : x970 = (x969 - x951))
    (ex971 : x971 = (x970 - x961))
    (ex974 : x974 = (x971 + x973))
    (ex975 : x975 = (x550 + x974))
    (ex976 : x976 = (s10 + x975))
    (ex977 : x977 = (-x944))
    (ex978 : x978 = (x977 - x954))
    (ex979 : x979 = (x978 - x964))
    (ex980 : x980 = (x979 - x973))
    (ex981 : x981 = (x670 + x980))
    (ex982 : x982 = (s11 + x981))
    (ey0 : y0 = (x932 + x947))
    (ey1 : y1 = (x957 + y0))
    (ey2 : y2 = (x967 + y1))
    (ey3 : y3 = (x976 + y2))
    (ey4 : y4 = (x982 + y3))
    (ey5 : y5 = (s6 + s7))
    (ey6 : y6 = (s8 + y5))
    (ey7 : y7 = (s9 + y6))
    (ey8 : y8 = (s10 + y7))
    (ey9 : y9 = (s11 + y8))
    (ey10 : y10 = (y4 - y9))
    (ey11 : y11 = (s24 + s25))
    (ey12 : y12 = (s26 + y11))
    (ey13 : y13 = (s27 + y12))
    (ey14 : y14 = (s28 + y13))
    (ey15 : y15 = (s29 + y14))
    (ey16 : y16 = (u0 * y15))
    : y10 = y16 := by
  linear_combination (-1) * ey16 + (-u0) * ey15 + (-u0) * ey14 + (-u0) * ey13 + (-u0) * ey12 + (-u0) * ey11 + ey10 + (-1) * ey9 + (-1) * ey8 + (-1) * ey7 + (-1) * ey6 + (-1) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex982 + ex981 + ex980 + ex979 + ex978 + ex977 + ex976 + ex975 + ex974 + ex971 + ex970 + ex969 + ex968 + ex967 + ex966 + ex965 + ex962 + ex959 + ex958 + ex957 + ex956 + ex955 + ex952 + ex949 + ex948 + ex947 + ex946 + ex945 + ex942 + ex939 + ex936 + ex933 + ex932 + ex931 + ex930 + ex927 + ex924 + ex670 + ex667 + ex664 + ex661 + ex658 + ex550 + ex549 + ex548 + ex547 + ex546 + ex537 + ex505 + ex472 + ex471 + ex438 + ex405 + ex404 + ex371 + ex338 + ex337 + ex303 + ex302 + ex268 + ex267 + ex233 + ex232 + ex198 + ex197 + ex163 + ex162 + ex129 + ex86 + ex85 + ex84 + ex83 + ex82 + ex81

/-- displacement balance y -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 11) + ((n 10) + ((n 9) + ((n 8) + ((n 6) + (n 7)))))) - ((s 11) + ((s 10) + ((s 9) + ((s 8) + ((s 6) + (s 7))))))) = ((u 0) * ((s 29) + ((s 28) + ((s 27) + ((s 26) + ((s 24) + (s 25)))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 0 40 rfl rfl), ← (Graph.state wf s u 29 rfl), ← (Graph.state wf s u 28 rfl), ← (Graph.state wf s u 27 rfl), ← (Graph.state wf s u 26 rfl), ← (Graph.state wf s u 24 rfl), ← (Graph.state wf s u 25 rfl)]
  exact core2 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 40) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 128) (g.valR s u 129) (g.valR s u 161) (g.valR s u 162) (g.valR s u 163) (g.valR s u 196) (g.valR s u 197) (g.valR s u 198) (g.valR s u 231) (g.valR s u 232) (g.valR s u 233) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 336) (g.valR s u 337) (g.valR s u 338) (g.valR s u 370) (g.valR s u 371) (g.valR s u 403) (g.valR s u 404) (g.valR s u 405) (g.valR s u 437) (g.valR s u 438) (g.valR s u 470) (g.valR s u 471) (g.valR s u 472) (g.valR s u 504) (g.valR s u 505) (g.valR s u 536) (g.valR s u 537) (g.valR s u 546) (g.valR s u 547) (g.valR s u 548) (g.valR s u 549) (g.valR s u 550) (g.valR s u 658) (g.valR s u 661) (g.valR s u 664) (g.valR s u 667) (g.valR s u 670) (g.valR s u 921) (g.valR s u 923) (g.valR s u 924) (g.valR s u 926) (g.valR s u 927) (g.valR s u 929) (g.valR s u 930) (g.valR s u 931) (g.valR s u 932) (g.valR s u 933) (g.valR s u 935) (g.valR s u 936) (g.valR s u 938) (g.valR s u 939) (g.valR s u 941) (g.valR s u 942) (g.valR s u 944) (g.valR s u 945) (g.valR s u 946) (g.valR s u 947) (g.valR s u 948) (g.valR s u 949) (g.valR s u 951) (g.valR s u 952) (g.valR s u 954) (g.valR s u 955) (g.valR s u 956) (g.valR s u 957) (g.valR s u 958) (g.valR s u 959) (g.valR s u 961) (g.valR s u 962) (g.valR s u 964) (g.valR s u 965) (g.valR s u 966) (g.valR s u 967) (g.valR s u 968) (g.valR s u 969) (g.valR s u 970) (g.valR s u 971) (g.valR s u 973) (g.valR s u 974) (g.valR s u 975) (g.valR s u 976) (g.valR s u 977) (g.valR s u 978) (g.valR s u 979) (g.valR s u 980) (g.valR s u 981) (g.valR s u 982) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 34 81 (.bin .mul 24 40) rfl rfl) (Graph.row wf s u 35 82 (.bin .mul 25 40) rfl rfl) (Graph.row wf s u 36 83 (.bin .mul 26 40) rfl rfl) (Graph.row wf s u 37 84 (.bin .mul 27 40) rfl rfl) (Graph.row wf s u 38 85 (.bin .mul 28 40) rfl rfl) (Graph.row wf s u 39 86 (.bin .mul 29 40) rfl rfl) (Graph.row wf s u 82 129 (.una .neg 128) rfl rfl) (Graph.row wf s u 115 162 (.bin .add 128 161) rfl rfl) (Graph.row wf s u 116 163 (.una .neg 161) rfl rfl) (Graph.row wf s u 150 197 (.bin .add 162 196) rfl rfl) (Graph.row wf s u 151 198 (.una .neg 196) rfl rfl) (Graph.row wf s u 185 232 (.bin .add 129 231) rfl rfl) (Graph.row wf s u 186 233 (.bin .sub 163 231) rfl rfl) (Graph.row wf s u 220 267 (.bin .add 197 266) rfl rfl) (Graph.row wf s u 221 268 (.una .neg 266) rfl rfl) (Graph.row wf s u 255 302 (.bin .add 232 301) rfl rfl) (Graph.row wf s u 256 303 (.bin .sub 268 301) rfl rfl) (Graph.row wf s u 290 337 (.bin .add 302 336) rfl rfl) (Graph.row wf s u 291 338 (.bin .sub 198 336) rfl rfl) (Graph.row wf s u 324 371 (.bin .add 337 370) rfl rfl) (Graph.row wf s u 357 404 (.bin .add 303 403) rfl rfl) (Graph.row wf s u 358 405 (.bin .sub 338 403) rfl rfl) (Graph.row wf s u 391 438 (.bin .add 404 437) rfl rfl) (Graph.row wf s u 424 471 (.bin .add 233 470) rfl rfl) (Graph.row wf s u 425 472 (.bin .sub 405 470) rfl rfl) (Graph.row wf s u 458 505 (.bin .add 471 504) rfl rfl) (Graph.row wf s u 490 537 (.bin .add 472 536) rfl rfl) (Graph.row wf s u 499 546 (.bin .add 81 267) rfl rfl) (Graph.row wf s u 500 547 (.bin .add 82 371) rfl rfl) (Graph.row wf s u 501 548 (.bin .add 83 438) rfl rfl) (Graph.row wf s u 502 549 (.bin .add 84 505) rfl rfl) (Graph.row wf s u 503 550 (.bin .add 85 537) rfl rfl) (Graph.row wf s u 611 658 (.una .neg 370) rfl rfl) (Graph.row wf s u 614 661 (.bin .sub 658 437) rfl rfl) (Graph.row wf s u 617 664 (.bin .sub 661 504) rfl rfl) (Graph.row wf s u 620 667 (.bin .sub 664 536) rfl rfl) (Graph.row wf s u 623 670 (.bin .add 86 667) rfl rfl) (Graph.row wf s u 877 924 (.bin .add 921 923) rfl rfl) (Graph.row wf s u 880 927 (.bin .add 924 926) rfl rfl) (Graph.row wf s u 883 930 (.bin .add 927 929) rfl rfl) (Graph.row wf s u 884 931 (.bin .add 546 930) rfl rfl) (Graph.row wf s u 885 932 (.bin .add 6 931) rfl rfl) (Graph.row wf s u 886 933 (.una .neg 921) rfl rfl) (Graph.row wf s u 889 936 (.bin .add 933 935) rfl rfl) (Graph.row wf s u 892 939 (.bin .add 936 938) rfl rfl) (Graph.row wf s u 895 942 (.bin .add 939 941) rfl rfl) (Graph.row wf s u 898 945 (.bin .add 942 944) rfl rfl) (Graph.row wf s u 899 946 (.bin .add 547 945) rfl rfl) (Graph.row wf s u 900 947 (.bin .add 7 946) rfl rfl) (Graph.row wf s u 901 948 (.una .neg 929) rfl rfl) (Graph.row wf s u 902 949 (.bin .sub 948 938) rfl rfl) (Graph.row wf s u 905 952 (.bin .add 949 951) rfl rfl) (Graph.row wf s u 908 955 (.bin .add 952 954) rfl rfl) (Graph.row wf s u 909 956 (.bin .add 548 955) rfl rfl) (Graph.row wf s u 910 957 (.bin .add 8 956) rfl rfl) (Graph.row wf s u 911 958 (.una .neg 923) rfl rfl) (Graph.row wf s u 912 959 (.bin .sub 958 935) rfl rfl) (Graph.row wf s u 915 962 (.bin .add 959 961) rfl rfl) (Graph.row wf s u 918 965 (.bin .add 962 964) rfl rfl) (Graph.row wf s u 919 966 (.bin .add 549 965) rfl rfl) (Graph.row wf s u 920 967 (.bin .add 9 966) rfl rfl) (Graph.row wf s u 921 968 (.una .neg 926) rfl rfl) (Graph.row wf s u 922 969 (.bin .sub 968 941) rfl rfl) (Graph.row wf s u 923 970 (.bin .sub 969 951) rfl rfl) (Graph.row wf s u 924 971 (.bin .sub 970 961) rfl rfl) (Graph.row wf s u 927 974 (.bin .add 971 973) rfl rfl) (Graph.row wf s u 928 975 (.bin .add 550 974) rfl rfl) (Graph.row wf s u 929 976 (.bin .add 10 975) rfl rfl) (Graph.row wf s u 930 977 (.una .neg 944) rfl rfl) (Graph.row wf s u 931 978 (.bin .sub 977 954) rfl rfl) (Graph.row wf s u 932 979 (.bin .sub 978 964) rfl rfl) (Graph.row wf s u 933 980 (.bin .sub 979 973) rfl rfl) (Graph.row wf s u 934 981 (.bin .add 670 980) rfl rfl) (Graph.row wf s u 935 982 (.bin .add 11 981) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s24 s25 s26 s27 s28 s29 u0 u6 x81 x82 x83 x84 x85 x86 x128 x129 x161 x162 x163 x196 x197 x198 x231 x232 x233 x266 x267 x268 x301 x302 x303 x336 x337 x338 x370 x371 x403 x404 x405 x437 x438 x470 x471 x472 x504 x505 x536 x537 x546 x547 x548 x549 x550 x658 x661 x664 x667 x670 x921 x923 x924 x926 x927 x929 x930 x931 x933 x935 x936 x938 x939 x941 x942 x944 x945 x946 x948 x949 x951 x952 x954 x955 x956 x958 x959 x961 x962 x964 x965 x966 x968 x969 x970 x971 x973 x974 x975 x977 x978 x979 x980 x981 x1046 x1047 x1048 x1049 x1056 x1057 x1058 x1059 x1060 x1061 x1071 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex81 : x81 = (s24 * u0))
    (ex82 : x82 = (s25 * u0))
    (ex83 : x83 = (s26 * u0))
    (ex84 : x84 = (s27 * u0))
    (ex85 : x85 = (s28 * u0))
    (ex86 : x86 = (s29 * u0))
    (ex129 : x129 = (-x128))
    (ex162 : x162 = (x128 + x161))
    (ex163 : x163 = (-x161))
    (ex197 : x197 = (x162 + x196))
    (ex198 : x198 = (-x196))
    (ex232 : x232 = (x129 + x231))
    (ex233 : x233 = (x163 - x231))
    (ex267 : x267 = (x197 + x266))
    (ex268 : x268 = (-x266))
    (ex302 : x302 = (x232 + x301))
    (ex303 : x303 = (x268 - x301))
    (ex337 : x337 = (x302 + x336))
    (ex338 : x338 = (x198 - x336))
    (ex371 : x371 = (x337 + x370))
    (ex404 : x404 = (x303 + x403))
    (ex405 : x405 = (x338 - x403))
    (ex438 : x438 = (x404 + x437))
    (ex471 : x471 = (x233 + x470))
    (ex472 : x472 = (x405 - x470))
    (ex505 : x505 = (x471 + x504))
    (ex537 : x537 = (x472 + x536))
    (ex546 : x546 = (x81 + x267))
    (ex547 : x547 = (x82 + x371))
    (ex548 : x548 = (x83 + x438))
    (ex549 : x549 = (x84 + x505))
    (ex550 : x550 = (x85 + x537))
    (ex658 : x658 = (-x370))
    (ex661 : x661 = (x658 - x437))
    (ex664 : x664 = (x661 - x504))
    (ex667 : x667 = (x664 - x536))
    (ex670 : x670 = (x86 + x667))
    (ex924 : x924 = (x921 + x923))
    (ex927 : x927 = (x924 + x926))
    (ex930 : x930 = (x927 + x929))
    (ex931 : x931 = (x546 + x930))
    (ex933 : x933 = (-x921))
    (ex936 : x936 = (x933 + x935))
    (ex939 : x939 = (x936 + x938))
    (ex942 : x942 = (x939 + x941))
    (ex945 : x945 = (x942 + x944))
    (ex946 : x946 = (x547 + x945))
    (ex948 : x948 = (-x929))
    (ex949 : x949 = (x948 - x938))
    (ex952 : x952 = (x949 + x951))
    (ex955 : x955 = (x952 + x954))
    (ex956 : x956 = (x548 + x955))
    (ex958 : x958 = (-x923))
    (ex959 : x959 = (x958 - x935))
    (ex962 : x962 = (x959 + x961))
    (ex965 : x965 = (x962 + x964))
    (ex966 : x966 = (x549 + x965))
    (ex968 : x968 = (-x926))
    (ex969 : x969 = (x968 - x941))
    (ex970 : x970 = (x969 - x951))
    (ex971 : x971 = (x970 - x961))
    (ex974 : x974 = (x971 + x973))
    (ex975 : x975 = (x550 + x974))
    (ex977 : x977 = (-x944))
    (ex978 : x978 = (x977 - x954))
    (ex979 : x979 = (x978 - x964))
    (ex980 : x980 = (x979 - x973))
    (ex981 : x981 = (x670 + x980))
    (ex1046 : x1046 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex1047 : x1047 = (x1046 - u6))
    (ex1048 : x1048 = u0⁻¹)
    (ex1049 : x1049 = (x1047 * x1048))
    (ex1056 : x1056 = (x931 * x1049))
    (ex1057 : x1057 = (x946 * x1049))
    (ex1058 : x1058 = (x956 * x1049))
    (ex1059 : x1059 = (x966 * x1049))
    (ex1060 : x1060 = (x975 * x1049))
    (ex1061 : x1061 = (x981 * x1049))
    (ex1071 : x1071 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g72 : x1071 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x1056 + x1057))
    (ey1 : y1 = (x1058 + y0))
    (ey2 : y2 = (x1059 + y1))
    (ey3 : y3 = (x1060 + y2))
    (ey4 : y4 = (x1061 + y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y5 - u6))
    (ey7 : y7 = (s24 + s25))
    (ey8 : y8 = (s26 + y7))
    (ey9 : y9 = (s27 + y8))
    (ey10 : y10 = (s28 + y9))
    (ey11 : y11 = (s29 + y10))
    (ey12 : y12 = (y6 * y11))
    : y4 = y12 := by
  have bd0 : (1/32:ℝ) ≤ u0 := by linear_combination g72 - ex1071
  have bd1 : 0 < (1/32:ℝ) := by norm_num
  have bd2 : 0 < u0 := lt_of_lt_of_le bd1 bd0
  have bd3 : u0 * x1048 = 1 := by rw [ex1048]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex1046 ey5
  linear_combination (-1) * ey12 + (-y6) * ey11 + (-y6) * ey10 + (-y6) * ey9 + (-y6) * ey8 + (-y6) * ey7 + (-s24 - s25 - s26 - s27 - s28 - s29) * ey6 + (-s24 - s25 - s26 - s27 - s28 - s29) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex1061 + ex1060 + ex1059 + ex1058 + ex1057 + ex1056 + (x931 + x946 + x956 + x966 + x975 + x981) * ex1049 + (x1048*x931 + x1048*x946 + x1048*x956 + x1048*x966 + x1048*x975 + x1048*x981) * ex1047 + (x1048*x931 + x1048*x946 + x1048*x956 + x1048*x966 + x1048*x975 + x1048*x981) * ex1046 + (-u6*x1048 + x1048) * ex981 + (-u6*x1048 + x1048) * ex980 + (-u6*x1048 + x1048) * ex979 + (-u6*x1048 + x1048) * ex978 + (-u6*x1048 + x1048) * ex977 + (-u6*x1048 + x1048) * ex975 + (-u6*x1048 + x1048) * ex974 + (-u6*x1048 + x1048) * ex971 + (-u6*x1048 + x1048) * ex970 + (-u6*x1048 + x1048) * ex969 + (-u6*x1048 + x1048) * ex968 + (-u6*x1048 + x1048) * ex966 + (-u6*x1048 + x1048) * ex965 + (-u6*x1048 + x1048) * ex962 + (-u6*x1048 + x1048) * ex959 + (-u6*x1048 + x1048) * ex958 + (-u6*x1048 + x1048) * ex956 + (-u6*x1048 + x1048) * ex955 + (-u6*x1048 + x1048) * ex952 + (-u6*x1048 + x1048) * ex949 + (-u6*x1048 + x1048) * ex948 + (-u6*x1048 + x1048) * ex946 + (-u6*x1048 + x1048) * ex945 + (-u6*x1048 + x1048) * ex942 + (-u6*x1048 + x1048) * ex939 + (-u6*x1048 + x1048) * ex936 + (-u6*x1048 + x1048) * ex933 + (-u6*x1048 + x1048) * ex931 + (-u6*x1048 + x1048) * ex930 + (-u6*x1048 + x1048) * ex927 + (-u6*x1048 + x1048) * ex924 + (-u6*x1048 + x1048) * ex670 + (-u6*x1048 + x1048) * ex667 + (-u6*x1048 + x1048) * ex664 + (-u6*x1048 + x1048) * ex661 + (-u6*x1048 + x1048) * ex658 + (-u6*x1048 + x1048) * ex550 + (-u6*x1048 + x1048) * ex549 + (-u6*x1048 + x1048) * ex548 + (-u6*x1048 + x1048) * ex547 + (-u6*x1048 + x1048) * ex546 + (-u6*x1048 + x1048) * ex537 + (-u6*x1048 + x1048) * ex505 + (-u6*x1048 + x1048) * ex472 + (-u6*x1048 + x1048) * ex471 + (-u6*x1048 + x1048) * ex438 + (-u6*x1048 + x1048) * ex405 + (-u6*x1048 + x1048) * ex404 + (-u6*x1048 + x1048) * ex371 + (-u6*x1048 + x1048) * ex338 + (-u6*x1048 + x1048) * ex337 + (-u6*x1048 + x1048) * ex303 + (-u6*x1048 + x1048) * ex302 + (-u6*x1048 + x1048) * ex268 + (-u6*x1048 + x1048) * ex267 + (-u6*x1048 + x1048) * ex233 + (-u6*x1048 + x1048) * ex232 + (-u6*x1048 + x1048) * ex198 + (-u6*x1048 + x1048) * ex197 + (-u6*x1048 + x1048) * ex163 + (-u6*x1048 + x1048) * ex162 + (-u6*x1048 + x1048) * ex129 + (-u6*x1048 + x1048) * ex86 + (s24 - s24*u6 + s25 - s25*u6 + s26 - s26*u6 + s27 - s27*u6 + s28 - s28*u6 + s29 - s29*u6) * bd3 + (-u6*x1048 + x1048) * ex85 + (-u6*x1048 + x1048) * ex84 + (-u6*x1048 + x1048) * ex83 + (-u6*x1048 + x1048) * ex82 + (-u6*x1048 + x1048) * ex81

/-- damped momentum balance y -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 29) + ((n 28) + ((n 27) + ((n 26) + ((n 24) + (n 25)))))) = (((1:ℝ) - (u 6)) * ((s 29) + ((s 28) + ((s 27) + ((s 26) + ((s 24) + (s 25)))))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 6 46 rfl rfl), ← (Graph.state wf s u 29 rfl), ← (Graph.state wf s u 28 rfl), ← (Graph.state wf s u 27 rfl), ← (Graph.state wf s u 26 rfl), ← (Graph.state wf s u 24 rfl), ← (Graph.state wf s u 25 rfl)]
  exact core3 (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 40) (g.valR s u 46) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 128) (g.valR s u 129) (g.valR s u 161) (g.valR s u 162) (g.valR s u 163) (g.valR s u 196) (g.valR s u 197) (g.valR s u 198) (g.valR s u 231) (g.valR s u 232) (g.valR s u 233) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 336) (g.valR s u 337) (g.valR s u 338) (g.valR s u 370) (g.valR s u 371) (g.valR s u 403) (g.valR s u 404) (g.valR s u 405) (g.valR s u 437) (g.valR s u 438) (g.valR s u 470) (g.valR s u 471) (g.valR s u 472) (g.valR s u 504) (g.valR s u 505) (g.valR s u 536) (g.valR s u 537) (g.valR s u 546) (g.valR s u 547) (g.valR s u 548) (g.valR s u 549) (g.valR s u 550) (g.valR s u 658) (g.valR s u 661) (g.valR s u 664) (g.valR s u 667) (g.valR s u 670) (g.valR s u 921) (g.valR s u 923) (g.valR s u 924) (g.valR s u 926) (g.valR s u 927) (g.valR s u 929) (g.valR s u 930) (g.valR s u 931) (g.valR s u 933) (g.valR s u 935) (g.valR s u 936) (g.valR s u 938) (g.valR s u 939) (g.valR s u 941) (g.valR s u 942) (g.valR s u 944) (g.valR s u 945) (g.valR s u 946) (g.valR s u 948) (g.valR s u 949) (g.valR s u 951) (g.valR s u 952) (g.valR s u 954) (g.valR s u 955) (g.valR s u 956) (g.valR s u 958) (g.valR s u 959) (g.valR s u 961) (g.valR s u 962) (g.valR s u 964) (g.valR s u 965) (g.valR s u 966) (g.valR s u 968) (g.valR s u 969) (g.valR s u 970) (g.valR s u 971) (g.valR s u 973) (g.valR s u 974) (g.valR s u 975) (g.valR s u 977) (g.valR s u 978) (g.valR s u 979) (g.valR s u 980) (g.valR s u 981) (g.valR s u 1046) (g.valR s u 1047) (g.valR s u 1048) (g.valR s u 1049) (g.valR s u 1056) (g.valR s u 1057) (g.valR s u 1058) (g.valR s u 1059) (g.valR s u 1060) (g.valR s u 1061) (g.valR s u 1071) _ _ _ _ _ (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 34 81 (.bin .mul 24 40) rfl rfl) (Graph.row wf s u 35 82 (.bin .mul 25 40) rfl rfl) (Graph.row wf s u 36 83 (.bin .mul 26 40) rfl rfl) (Graph.row wf s u 37 84 (.bin .mul 27 40) rfl rfl) (Graph.row wf s u 38 85 (.bin .mul 28 40) rfl rfl) (Graph.row wf s u 39 86 (.bin .mul 29 40) rfl rfl) (Graph.row wf s u 82 129 (.una .neg 128) rfl rfl) (Graph.row wf s u 115 162 (.bin .add 128 161) rfl rfl) (Graph.row wf s u 116 163 (.una .neg 161) rfl rfl) (Graph.row wf s u 150 197 (.bin .add 162 196) rfl rfl) (Graph.row wf s u 151 198 (.una .neg 196) rfl rfl) (Graph.row wf s u 185 232 (.bin .add 129 231) rfl rfl) (Graph.row wf s u 186 233 (.bin .sub 163 231) rfl rfl) (Graph.row wf s u 220 267 (.bin .add 197 266) rfl rfl) (Graph.row wf s u 221 268 (.una .neg 266) rfl rfl) (Graph.row wf s u 255 302 (.bin .add 232 301) rfl rfl) (Graph.row wf s u 256 303 (.bin .sub 268 301) rfl rfl) (Graph.row wf s u 290 337 (.bin .add 302 336) rfl rfl) (Graph.row wf s u 291 338 (.bin .sub 198 336) rfl rfl) (Graph.row wf s u 324 371 (.bin .add 337 370) rfl rfl) (Graph.row wf s u 357 404 (.bin .add 303 403) rfl rfl) (Graph.row wf s u 358 405 (.bin .sub 338 403) rfl rfl) (Graph.row wf s u 391 438 (.bin .add 404 437) rfl rfl) (Graph.row wf s u 424 471 (.bin .add 233 470) rfl rfl) (Graph.row wf s u 425 472 (.bin .sub 405 470) rfl rfl) (Graph.row wf s u 458 505 (.bin .add 471 504) rfl rfl) (Graph.row wf s u 490 537 (.bin .add 472 536) rfl rfl) (Graph.row wf s u 499 546 (.bin .add 81 267) rfl rfl) (Graph.row wf s u 500 547 (.bin .add 82 371) rfl rfl) (Graph.row wf s u 501 548 (.bin .add 83 438) rfl rfl) (Graph.row wf s u 502 549 (.bin .add 84 505) rfl rfl) (Graph.row wf s u 503 550 (.bin .add 85 537) rfl rfl) (Graph.row wf s u 611 658 (.una .neg 370) rfl rfl) (Graph.row wf s u 614 661 (.bin .sub 658 437) rfl rfl) (Graph.row wf s u 617 664 (.bin .sub 661 504) rfl rfl) (Graph.row wf s u 620 667 (.bin .sub 664 536) rfl rfl) (Graph.row wf s u 623 670 (.bin .add 86 667) rfl rfl) (Graph.row wf s u 877 924 (.bin .add 921 923) rfl rfl) (Graph.row wf s u 880 927 (.bin .add 924 926) rfl rfl) (Graph.row wf s u 883 930 (.bin .add 927 929) rfl rfl) (Graph.row wf s u 884 931 (.bin .add 546 930) rfl rfl) (Graph.row wf s u 886 933 (.una .neg 921) rfl rfl) (Graph.row wf s u 889 936 (.bin .add 933 935) rfl rfl) (Graph.row wf s u 892 939 (.bin .add 936 938) rfl rfl) (Graph.row wf s u 895 942 (.bin .add 939 941) rfl rfl) (Graph.row wf s u 898 945 (.bin .add 942 944) rfl rfl) (Graph.row wf s u 899 946 (.bin .add 547 945) rfl rfl) (Graph.row wf s u 901 948 (.una .neg 929) rfl rfl) (Graph.row wf s u 902 949 (.bin .sub 948 938) rfl rfl) (Graph.row wf s u 905 952 (.bin .add 949 951) rfl rfl) (Graph.row wf s u 908 955 (.bin .add 952 954) rfl rfl) (Graph.row wf s u 909 956 (.bin .add 548 955) rfl rfl) (Graph.row wf s u 911 958 (.una .neg 923) rfl rfl) (Graph.row wf s u 912 959 (.bin .sub 958 935) rfl rfl) (Graph.row wf s u 915 962 (.bin .add 959 961) rfl rfl) (Graph.row wf s u 918 965 (.bin .add 962 964) rfl rfl) (Graph.row wf s u 919 966 (.bin .add 549 965) rfl rfl) (Graph.row wf s u 921 968 (.una .neg 926) rfl rfl) (Graph.row wf s u 922 969 (.bin .sub 968 941) rfl rfl) (Graph.row wf s u 923 970 (.bin .sub 969 951) rfl rfl) (Graph.row wf s u 924 971 (.bin .sub 970 961) rfl rfl) (Graph.row wf s u 927 974 (.bin .add 971 973) rfl rfl) (Graph.row wf s u 928 975 (.bin .add 550 974) rfl rfl) (Graph.row wf s u 930 977 (.una .neg 944) rfl rfl) (Graph.row wf s u 931 978 (.bin .sub 977 954) rfl rfl) (Graph.row wf s u 932 979 (.bin .sub 978 964) rfl rfl) (Graph.row wf s u 933 980 (.bin .sub 979 973) rfl rfl) (Graph.row wf s u 934 981 (.bin .add 670 980) rfl rfl) (Graph.row wf s u 999 1046 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1000 1047 (.bin .sub 1046 46) rfl rfl) (Graph.row wf s u 1001 1048 (.una .rcp 40) rfl rfl) (Graph.row wf s u 1002 1049 (.bin .mul 1047 1048) rfl rfl) (Graph.row wf s u 1009 1056 (.bin .mul 931 1049) rfl rfl) (Graph.row wf s u 1010 1057 (.bin .mul 946 1049) rfl rfl) (Graph.row wf s u 1011 1058 (.bin .mul 956 1049) rfl rfl) (Graph.row wf s u 1012 1059 (.bin .mul 966 1049) rfl rfl) (Graph.row wf s u 1013 1060 (.bin .mul 975 1049) rfl rfl) (Graph.row wf s u 1014 1061 (.bin .mul 981 1049) rfl rfl) (Graph.row wf s u 1024 1071 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 72 ⟨.ge, 40, 1071⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s12 s13 s14 s15 s16 s17 s30 s31 s32 s33 s34 s35 u0 u5 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x131 x132 x165 x166 x167 x200 x201 x202 x235 x236 x237 x270 x271 x272 x305 x306 x307 x340 x341 x342 x373 x374 x407 x408 x409 x440 x441 x474 x475 x476 x507 x508 x539 x540 x551 x552 x553 x554 x555 x659 x662 x665 x668 x671 x984 x986 x987 x989 x990 x992 x993 x994 x995 x996 x998 x999 x1001 x1002 x1004 x1005 x1007 x1008 x1009 x1010 x1011 x1012 x1014 x1015 x1017 x1018 x1019 x1020 x1021 x1022 x1024 x1025 x1027 x1028 x1029 x1030 x1031 x1032 x1033 x1034 x1036 x1037 x1038 x1039 x1040 x1041 x1042 x1043 x1044 x1045 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 : ℝ)
    (ex87 : x87 = (u0 * u5))
    (ex88 : x88 = (s30 - x87))
    (ex89 : x89 = (u0 * x88))
    (ex90 : x90 = (s31 - x87))
    (ex91 : x91 = (u0 * x90))
    (ex92 : x92 = (s32 - x87))
    (ex93 : x93 = (u0 * x92))
    (ex94 : x94 = (s33 - x87))
    (ex95 : x95 = (u0 * x94))
    (ex96 : x96 = (s34 - x87))
    (ex97 : x97 = (u0 * x96))
    (ex98 : x98 = (s35 - x87))
    (ex99 : x99 = (u0 * x98))
    (ex132 : x132 = (-x131))
    (ex166 : x166 = (x131 + x165))
    (ex167 : x167 = (-x165))
    (ex201 : x201 = (x166 + x200))
    (ex202 : x202 = (-x200))
    (ex236 : x236 = (x132 + x235))
    (ex237 : x237 = (x167 - x235))
    (ex271 : x271 = (x201 + x270))
    (ex272 : x272 = (-x270))
    (ex306 : x306 = (x236 + x305))
    (ex307 : x307 = (x272 - x305))
    (ex341 : x341 = (x306 + x340))
    (ex342 : x342 = (x202 - x340))
    (ex374 : x374 = (x341 + x373))
    (ex408 : x408 = (x307 + x407))
    (ex409 : x409 = (x342 - x407))
    (ex441 : x441 = (x408 + x440))
    (ex475 : x475 = (x237 + x474))
    (ex476 : x476 = (x409 - x474))
    (ex508 : x508 = (x475 + x507))
    (ex540 : x540 = (x476 + x539))
    (ex551 : x551 = (x89 + x271))
    (ex552 : x552 = (x91 + x374))
    (ex553 : x553 = (x93 + x441))
    (ex554 : x554 = (x95 + x508))
    (ex555 : x555 = (x97 + x540))
    (ex659 : x659 = (-x373))
    (ex662 : x662 = (x659 - x440))
    (ex665 : x665 = (x662 - x507))
    (ex668 : x668 = (x665 - x539))
    (ex671 : x671 = (x99 + x668))
    (ex987 : x987 = (x984 + x986))
    (ex990 : x990 = (x987 + x989))
    (ex993 : x993 = (x990 + x992))
    (ex994 : x994 = (x551 + x993))
    (ex995 : x995 = (s12 + x994))
    (ex996 : x996 = (-x984))
    (ex999 : x999 = (x996 + x998))
    (ex1002 : x1002 = (x999 + x1001))
    (ex1005 : x1005 = (x1002 + x1004))
    (ex1008 : x1008 = (x1005 + x1007))
    (ex1009 : x1009 = (x552 + x1008))
    (ex1010 : x1010 = (s13 + x1009))
    (ex1011 : x1011 = (-x992))
    (ex1012 : x1012 = (x1011 - x1001))
    (ex1015 : x1015 = (x1012 + x1014))
    (ex1018 : x1018 = (x1015 + x1017))
    (ex1019 : x1019 = (x553 + x1018))
    (ex1020 : x1020 = (s14 + x1019))
    (ex1021 : x1021 = (-x986))
    (ex1022 : x1022 = (x1021 - x998))
    (ex1025 : x1025 = (x1022 + x1024))
    (ex1028 : x1028 = (x1025 + x1027))
    (ex1029 : x1029 = (x554 + x1028))
    (ex1030 : x1030 = (s15 + x1029))
    (ex1031 : x1031 = (-x989))
    (ex1032 : x1032 = (x1031 - x1004))
    (ex1033 : x1033 = (x1032 - x1014))
    (ex1034 : x1034 = (x1033 - x1024))
    (ex1037 : x1037 = (x1034 + x1036))
    (ex1038 : x1038 = (x555 + x1037))
    (ex1039 : x1039 = (s16 + x1038))
    (ex1040 : x1040 = (-x1007))
    (ex1041 : x1041 = (x1040 - x1017))
    (ex1042 : x1042 = (x1041 - x1027))
    (ex1043 : x1043 = (x1042 - x1036))
    (ex1044 : x1044 = (x671 + x1043))
    (ex1045 : x1045 = (s17 + x1044))
    (ey0 : y0 = (x995 + x1010))
    (ey1 : y1 = (x1020 + y0))
    (ey2 : y2 = (x1030 + y1))
    (ey3 : y3 = (x1039 + y2))
    (ey4 : y4 = (x1045 + y3))
    (ey5 : y5 = (s12 + s13))
    (ey6 : y6 = (s14 + y5))
    (ey7 : y7 = (s15 + y6))
    (ey8 : y8 = (s16 + y7))
    (ey9 : y9 = (s17 + y8))
    (ey10 : y10 = (y4 - y9))
    (ey11 : y11 = (s30 + s31))
    (ey12 : y12 = (s32 + y11))
    (ey13 : y13 = (s33 + y12))
    (ey14 : y14 = (s34 + y13))
    (ey15 : y15 = (s35 + y14))
    (ey16 : y16 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey17 : y17 = (u5 * y16))
    (ey18 : y18 = (u0 * y17))
    (ey19 : y19 = (y15 - y18))
    (ey20 : y20 = (u0 * y19))
    : y10 = y20 := by
  norm_num at ey16
  linear_combination (-1) * ey20 + (-u0) * ey19 + (u0) * ey18 + (u0^(2:ℕ)) * ey17 + (u0^(2:ℕ)*u5) * ey16 + (-u0) * ey15 + (-u0) * ey14 + (-u0) * ey13 + (-u0) * ey12 + (-u0) * ey11 + ey10 + (-1) * ey9 + (-1) * ey8 + (-1) * ey7 + (-1) * ey6 + (-1) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex1045 + ex1044 + ex1043 + ex1042 + ex1041 + ex1040 + ex1039 + ex1038 + ex1037 + ex1034 + ex1033 + ex1032 + ex1031 + ex1030 + ex1029 + ex1028 + ex1025 + ex1022 + ex1021 + ex1020 + ex1019 + ex1018 + ex1015 + ex1012 + ex1011 + ex1010 + ex1009 + ex1008 + ex1005 + ex1002 + ex999 + ex996 + ex995 + ex994 + ex993 + ex990 + ex987 + ex671 + ex668 + ex665 + ex662 + ex659 + ex555 + ex554 + ex553 + ex552 + ex551 + ex540 + ex508 + ex476 + ex475 + ex441 + ex409 + ex408 + ex374 + ex342 + ex341 + ex307 + ex306 + ex272 + ex271 + ex237 + ex236 + ex202 + ex201 + ex167 + ex166 + ex132 + ex99 + (u0) * ex98 + ex97 + (u0) * ex96 + ex95 + (u0) * ex94 + ex93 + (u0) * ex92 + ex91 + (u0) * ex90 + ex89 + (u0) * ex88 + (-6*u0) * ex87

/-- displacement balance z -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 17) + ((n 16) + ((n 15) + ((n 14) + ((n 12) + (n 13)))))) - ((s 17) + ((s 16) + ((s 15) + ((s 14) + ((s 12) + (s 13))))))) = ((u 0) * (((s 35) + ((s 34) + ((s 33) + ((s 32) + ((s 30) + (s 31)))))) - ((u 0) * ((u 5) * (6:ℝ)))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 17 rfl), ← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 15 rfl), ← (Graph.state wf s u 14 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.input wf s u 0 40 rfl rfl), ← (Graph.state wf s u 35 rfl), ← (Graph.state wf s u 34 rfl), ← (Graph.state wf s u 33 rfl), ← (Graph.state wf s u 32 rfl), ← (Graph.state wf s u 30 rfl), ← (Graph.state wf s u 31 rfl), ← (Graph.input wf s u 5 45 rfl rfl)]
  exact core4 (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 40) (g.valR s u 45) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 131) (g.valR s u 132) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 270) (g.valR s u 271) (g.valR s u 272) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 340) (g.valR s u 341) (g.valR s u 342) (g.valR s u 373) (g.valR s u 374) (g.valR s u 407) (g.valR s u 408) (g.valR s u 409) (g.valR s u 440) (g.valR s u 441) (g.valR s u 474) (g.valR s u 475) (g.valR s u 476) (g.valR s u 507) (g.valR s u 508) (g.valR s u 539) (g.valR s u 540) (g.valR s u 551) (g.valR s u 552) (g.valR s u 553) (g.valR s u 554) (g.valR s u 555) (g.valR s u 659) (g.valR s u 662) (g.valR s u 665) (g.valR s u 668) (g.valR s u 671) (g.valR s u 984) (g.valR s u 986) (g.valR s u 987) (g.valR s u 989) (g.valR s u 990) (g.valR s u 992) (g.valR s u 993) (g.valR s u 994) (g.valR s u 995) (g.valR s u 996) (g.valR s u 998) (g.valR s u 999) (g.valR s u 1001) (g.valR s u 1002) (g.valR s u 1004) (g.valR s u 1005) (g.valR s u 1007) (g.valR s u 1008) (g.valR s u 1009) (g.valR s u 1010) (g.valR s u 1011) (g.valR s u 1012) (g.valR s u 1014) (g.valR s u 1015) (g.valR s u 1017) (g.valR s u 1018) (g.valR s u 1019) (g.valR s u 1020) (g.valR s u 1021) (g.valR s u 1022) (g.valR s u 1024) (g.valR s u 1025) (g.valR s u 1027) (g.valR s u 1028) (g.valR s u 1029) (g.valR s u 1030) (g.valR s u 1031) (g.valR s u 1032) (g.valR s u 1033) (g.valR s u 1034) (g.valR s u 1036) (g.valR s u 1037) (g.valR s u 1038) (g.valR s u 1039) (g.valR s u 1040) (g.valR s u 1041) (g.valR s u 1042) (g.valR s u 1043) (g.valR s u 1044) (g.valR s u 1045) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (6:ℝ) _ _ _ _ (Graph.row wf s u 40 87 (.bin .mul 40 45) rfl rfl) (Graph.row wf s u 41 88 (.bin .sub 30 87) rfl rfl) (Graph.row wf s u 42 89 (.bin .mul 40 88) rfl rfl) (Graph.row wf s u 43 90 (.bin .sub 31 87) rfl rfl) (Graph.row wf s u 44 91 (.bin .mul 40 90) rfl rfl) (Graph.row wf s u 45 92 (.bin .sub 32 87) rfl rfl) (Graph.row wf s u 46 93 (.bin .mul 40 92) rfl rfl) (Graph.row wf s u 47 94 (.bin .sub 33 87) rfl rfl) (Graph.row wf s u 48 95 (.bin .mul 40 94) rfl rfl) (Graph.row wf s u 49 96 (.bin .sub 34 87) rfl rfl) (Graph.row wf s u 50 97 (.bin .mul 40 96) rfl rfl) (Graph.row wf s u 51 98 (.bin .sub 35 87) rfl rfl) (Graph.row wf s u 52 99 (.bin .mul 40 98) rfl rfl) (Graph.row wf s u 85 132 (.una .neg 131) rfl rfl) (Graph.row wf s u 119 166 (.bin .add 131 165) rfl rfl) (Graph.row wf s u 120 167 (.una .neg 165) rfl rfl) (Graph.row wf s u 154 201 (.bin .add 166 200) rfl rfl) (Graph.row wf s u 155 202 (.una .neg 200) rfl rfl) (Graph.row wf s u 189 236 (.bin .add 132 235) rfl rfl) (Graph.row wf s u 190 237 (.bin .sub 167 235) rfl rfl) (Graph.row wf s u 224 271 (.bin .add 201 270) rfl rfl) (Graph.row wf s u 225 272 (.una .neg 270) rfl rfl) (Graph.row wf s u 259 306 (.bin .add 236 305) rfl rfl) (Graph.row wf s u 260 307 (.bin .sub 272 305) rfl rfl) (Graph.row wf s u 294 341 (.bin .add 306 340) rfl rfl) (Graph.row wf s u 295 342 (.bin .sub 202 340) rfl rfl) (Graph.row wf s u 327 374 (.bin .add 341 373) rfl rfl) (Graph.row wf s u 361 408 (.bin .add 307 407) rfl rfl) (Graph.row wf s u 362 409 (.bin .sub 342 407) rfl rfl) (Graph.row wf s u 394 441 (.bin .add 408 440) rfl rfl) (Graph.row wf s u 428 475 (.bin .add 237 474) rfl rfl) (Graph.row wf s u 429 476 (.bin .sub 409 474) rfl rfl) (Graph.row wf s u 461 508 (.bin .add 475 507) rfl rfl) (Graph.row wf s u 493 540 (.bin .add 476 539) rfl rfl) (Graph.row wf s u 504 551 (.bin .add 89 271) rfl rfl) (Graph.row wf s u 505 552 (.bin .add 91 374) rfl rfl) (Graph.row wf s u 506 553 (.bin .add 93 441) rfl rfl) (Graph.row wf s u 507 554 (.bin .add 95 508) rfl rfl) (Graph.row wf s u 508 555 (.bin .add 97 540) rfl rfl) (Graph.row wf s u 612 659 (.una .neg 373) rfl rfl) (Graph.row wf s u 615 662 (.bin .sub 659 440) rfl rfl) (Graph.row wf s u 618 665 (.bin .sub 662 507) rfl rfl) (Graph.row wf s u 621 668 (.bin .sub 665 539) rfl rfl) (Graph.row wf s u 624 671 (.bin .add 99 668) rfl rfl) (Graph.row wf s u 940 987 (.bin .add 984 986) rfl rfl) (Graph.row wf s u 943 990 (.bin .add 987 989) rfl rfl) (Graph.row wf s u 946 993 (.bin .add 990 992) rfl rfl) (Graph.row wf s u 947 994 (.bin .add 551 993) rfl rfl) (Graph.row wf s u 948 995 (.bin .add 12 994) rfl rfl) (Graph.row wf s u 949 996 (.una .neg 984) rfl rfl) (Graph.row wf s u 952 999 (.bin .add 996 998) rfl rfl) (Graph.row wf s u 955 1002 (.bin .add 999 1001) rfl rfl) (Graph.row wf s u 958 1005 (.bin .add 1002 1004) rfl rfl) (Graph.row wf s u 961 1008 (.bin .add 1005 1007) rfl rfl) (Graph.row wf s u 962 1009 (.bin .add 552 1008) rfl rfl) (Graph.row wf s u 963 1010 (.bin .add 13 1009) rfl rfl) (Graph.row wf s u 964 1011 (.una .neg 992) rfl rfl) (Graph.row wf s u 965 1012 (.bin .sub 1011 1001) rfl rfl) (Graph.row wf s u 968 1015 (.bin .add 1012 1014) rfl rfl) (Graph.row wf s u 971 1018 (.bin .add 1015 1017) rfl rfl) (Graph.row wf s u 972 1019 (.bin .add 553 1018) rfl rfl) (Graph.row wf s u 973 1020 (.bin .add 14 1019) rfl rfl) (Graph.row wf s u 974 1021 (.una .neg 986) rfl rfl) (Graph.row wf s u 975 1022 (.bin .sub 1021 998) rfl rfl) (Graph.row wf s u 978 1025 (.bin .add 1022 1024) rfl rfl) (Graph.row wf s u 981 1028 (.bin .add 1025 1027) rfl rfl) (Graph.row wf s u 982 1029 (.bin .add 554 1028) rfl rfl) (Graph.row wf s u 983 1030 (.bin .add 15 1029) rfl rfl) (Graph.row wf s u 984 1031 (.una .neg 989) rfl rfl) (Graph.row wf s u 985 1032 (.bin .sub 1031 1004) rfl rfl) (Graph.row wf s u 986 1033 (.bin .sub 1032 1014) rfl rfl) (Graph.row wf s u 987 1034 (.bin .sub 1033 1024) rfl rfl) (Graph.row wf s u 990 1037 (.bin .add 1034 1036) rfl rfl) (Graph.row wf s u 991 1038 (.bin .add 555 1037) rfl rfl) (Graph.row wf s u 992 1039 (.bin .add 16 1038) rfl rfl) (Graph.row wf s u 993 1040 (.una .neg 1007) rfl rfl) (Graph.row wf s u 994 1041 (.bin .sub 1040 1017) rfl rfl) (Graph.row wf s u 995 1042 (.bin .sub 1041 1027) rfl rfl) (Graph.row wf s u 996 1043 (.bin .sub 1042 1036) rfl rfl) (Graph.row wf s u 997 1044 (.bin .add 671 1043) rfl rfl) (Graph.row wf s u 998 1045 (.bin .add 17 1044) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core5 (s30 s31 s32 s33 s34 s35 u0 u5 u6 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x131 x132 x165 x166 x167 x200 x201 x202 x235 x236 x237 x270 x271 x272 x305 x306 x307 x340 x341 x342 x373 x374 x407 x408 x409 x440 x441 x474 x475 x476 x507 x508 x539 x540 x551 x552 x553 x554 x555 x659 x662 x665 x668 x671 x984 x986 x987 x989 x990 x992 x993 x994 x996 x998 x999 x1001 x1002 x1004 x1005 x1007 x1008 x1009 x1011 x1012 x1014 x1015 x1017 x1018 x1019 x1021 x1022 x1024 x1025 x1027 x1028 x1029 x1031 x1032 x1033 x1034 x1036 x1037 x1038 x1040 x1041 x1042 x1043 x1044 x1046 x1047 x1048 x1049 x1062 x1063 x1064 x1065 x1066 x1067 x1071 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex87 : x87 = (u0 * u5))
    (ex88 : x88 = (s30 - x87))
    (ex89 : x89 = (u0 * x88))
    (ex90 : x90 = (s31 - x87))
    (ex91 : x91 = (u0 * x90))
    (ex92 : x92 = (s32 - x87))
    (ex93 : x93 = (u0 * x92))
    (ex94 : x94 = (s33 - x87))
    (ex95 : x95 = (u0 * x94))
    (ex96 : x96 = (s34 - x87))
    (ex97 : x97 = (u0 * x96))
    (ex98 : x98 = (s35 - x87))
    (ex99 : x99 = (u0 * x98))
    (ex132 : x132 = (-x131))
    (ex166 : x166 = (x131 + x165))
    (ex167 : x167 = (-x165))
    (ex201 : x201 = (x166 + x200))
    (ex202 : x202 = (-x200))
    (ex236 : x236 = (x132 + x235))
    (ex237 : x237 = (x167 - x235))
    (ex271 : x271 = (x201 + x270))
    (ex272 : x272 = (-x270))
    (ex306 : x306 = (x236 + x305))
    (ex307 : x307 = (x272 - x305))
    (ex341 : x341 = (x306 + x340))
    (ex342 : x342 = (x202 - x340))
    (ex374 : x374 = (x341 + x373))
    (ex408 : x408 = (x307 + x407))
    (ex409 : x409 = (x342 - x407))
    (ex441 : x441 = (x408 + x440))
    (ex475 : x475 = (x237 + x474))
    (ex476 : x476 = (x409 - x474))
    (ex508 : x508 = (x475 + x507))
    (ex540 : x540 = (x476 + x539))
    (ex551 : x551 = (x89 + x271))
    (ex552 : x552 = (x91 + x374))
    (ex553 : x553 = (x93 + x441))
    (ex554 : x554 = (x95 + x508))
    (ex555 : x555 = (x97 + x540))
    (ex659 : x659 = (-x373))
    (ex662 : x662 = (x659 - x440))
    (ex665 : x665 = (x662 - x507))
    (ex668 : x668 = (x665 - x539))
    (ex671 : x671 = (x99 + x668))
    (ex987 : x987 = (x984 + x986))
    (ex990 : x990 = (x987 + x989))
    (ex993 : x993 = (x990 + x992))
    (ex994 : x994 = (x551 + x993))
    (ex996 : x996 = (-x984))
    (ex999 : x999 = (x996 + x998))
    (ex1002 : x1002 = (x999 + x1001))
    (ex1005 : x1005 = (x1002 + x1004))
    (ex1008 : x1008 = (x1005 + x1007))
    (ex1009 : x1009 = (x552 + x1008))
    (ex1011 : x1011 = (-x992))
    (ex1012 : x1012 = (x1011 - x1001))
    (ex1015 : x1015 = (x1012 + x1014))
    (ex1018 : x1018 = (x1015 + x1017))
    (ex1019 : x1019 = (x553 + x1018))
    (ex1021 : x1021 = (-x986))
    (ex1022 : x1022 = (x1021 - x998))
    (ex1025 : x1025 = (x1022 + x1024))
    (ex1028 : x1028 = (x1025 + x1027))
    (ex1029 : x1029 = (x554 + x1028))
    (ex1031 : x1031 = (-x989))
    (ex1032 : x1032 = (x1031 - x1004))
    (ex1033 : x1033 = (x1032 - x1014))
    (ex1034 : x1034 = (x1033 - x1024))
    (ex1037 : x1037 = (x1034 + x1036))
    (ex1038 : x1038 = (x555 + x1037))
    (ex1040 : x1040 = (-x1007))
    (ex1041 : x1041 = (x1040 - x1017))
    (ex1042 : x1042 = (x1041 - x1027))
    (ex1043 : x1043 = (x1042 - x1036))
    (ex1044 : x1044 = (x671 + x1043))
    (ex1046 : x1046 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex1047 : x1047 = (x1046 - u6))
    (ex1048 : x1048 = u0⁻¹)
    (ex1049 : x1049 = (x1047 * x1048))
    (ex1062 : x1062 = (x994 * x1049))
    (ex1063 : x1063 = (x1009 * x1049))
    (ex1064 : x1064 = (x1019 * x1049))
    (ex1065 : x1065 = (x1029 * x1049))
    (ex1066 : x1066 = (x1038 * x1049))
    (ex1067 : x1067 = (x1044 * x1049))
    (ex1071 : x1071 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g72 : x1071 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x1062 + x1063))
    (ey1 : y1 = (x1064 + y0))
    (ey2 : y2 = (x1065 + y1))
    (ey3 : y3 = (x1066 + y2))
    (ey4 : y4 = (x1067 + y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y5 - u6))
    (ey7 : y7 = (s30 + s31))
    (ey8 : y8 = (s32 + y7))
    (ey9 : y9 = (s33 + y8))
    (ey10 : y10 = (s34 + y9))
    (ey11 : y11 = (s35 + y10))
    (ey12 : y12 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey13 : y13 = (u5 * y12))
    (ey14 : y14 = (u0 * y13))
    (ey15 : y15 = (y11 - y14))
    (ey16 : y16 = (y6 * y15))
    : y4 = y16 := by
  have bd0 : (1/32:ℝ) ≤ u0 := by linear_combination g72 - ex1071
  have bd1 : 0 < (1/32:ℝ) := by norm_num
  have bd2 : 0 < u0 := lt_of_lt_of_le bd1 bd0
  have bd3 : u0 * x1048 = 1 := by rw [ex1048]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex1046 ey12 ey5
  linear_combination (-1) * ey16 + (-y6) * ey15 + (y6) * ey14 + (u0*y6) * ey13 + (u0*u5*y6) * ey12 + (-y6) * ey11 + (-y6) * ey10 + (-y6) * ey9 + (-y6) * ey8 + (-y6) * ey7 + (-s30 - s31 - s32 - s33 - s34 - s35 + 6*u0*u5) * ey6 + (-s30 - s31 - s32 - s33 - s34 - s35 + 6*u0*u5) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex1067 + ex1066 + ex1065 + ex1064 + ex1063 + ex1062 + (x1009 + x1019 + x1029 + x1038 + x1044 + x994) * ex1049 + (x1009*x1048 + x1019*x1048 + x1029*x1048 + x1038*x1048 + x1044*x1048 + x1048*x994) * ex1047 + (x1009*x1048 + x1019*x1048 + x1029*x1048 + x1038*x1048 + x1044*x1048 + x1048*x994) * ex1046 + (-u6*x1048 + x1048) * ex1044 + (-u6*x1048 + x1048) * ex1043 + (-u6*x1048 + x1048) * ex1042 + (-u6*x1048 + x1048) * ex1041 + (-u6*x1048 + x1048) * ex1040 + (-u6*x1048 + x1048) * ex1038 + (-u6*x1048 + x1048) * ex1037 + (-u6*x1048 + x1048) * ex1034 + (-u6*x1048 + x1048) * ex1033 + (-u6*x1048 + x1048) * ex1032 + (-u6*x1048 + x1048) * ex1031 + (-u6*x1048 + x1048) * ex1029 + (-u6*x1048 + x1048) * ex1028 + (-u6*x1048 + x1048) * ex1025 + (-u6*x1048 + x1048) * ex1022 + (-u6*x1048 + x1048) * ex1021 + (-u6*x1048 + x1048) * ex1019 + (-u6*x1048 + x1048) * ex1018 + (-u6*x1048 + x1048) * ex1015 + (-u6*x1048 + x1048) * ex1012 + (-u6*x1048 + x1048) * ex1011 + (-u6*x1048 + x1048) * ex1009 + (-u6*x1048 + x1048) * ex1008 + (-u6*x1048 + x1048) * ex1005 + (-u6*x1048 + x1048) * ex1002 + (-u6*x1048 + x1048) * ex999 + (-u6*x1048 + x1048) * ex996 + (-u6*x1048 + x1048) * ex994 + (-u6*x1048 + x1048) * ex993 + (-u6*x1048 + x1048) * ex990 + (-u6*x1048 + x1048) * ex987 + (-u6*x1048 + x1048) * ex671 + (-u6*x1048 + x1048) * ex668 + (-u6*x1048 + x1048) * ex665 + (-u6*x1048 + x1048) * ex662 + (-u6*x1048 + x1048) * ex659 + (-u6*x1048 + x1048) * ex555 + (-u6*x1048 + x1048) * ex554 + (-u6*x1048 + x1048) * ex553 + (-u6*x1048 + x1048) * ex552 + (-u6*x1048 + x1048) * ex551 + (-u6*x1048 + x1048) * ex540 + (-u6*x1048 + x1048) * ex508 + (-u6*x1048 + x1048) * ex476 + (-u6*x1048 + x1048) * ex475 + (-u6*x1048 + x1048) * ex441 + (-u6*x1048 + x1048) * ex409 + (-u6*x1048 + x1048) * ex408 + (-u6*x1048 + x1048) * ex374 + (-u6*x1048 + x1048) * ex342 + (-u6*x1048 + x1048) * ex341 + (-u6*x1048 + x1048) * ex307 + (-u6*x1048 + x1048) * ex306 + (-u6*x1048 + x1048) * ex272 + (-u6*x1048 + x1048) * ex271 + (-u6*x1048 + x1048) * ex237 + (-u6*x1048 + x1048) * ex236 + (-u6*x1048 + x1048) * ex202 + (-u6*x1048 + x1048) * ex201 + (-u6*x1048 + x1048) * ex167 + (-u6*x1048 + x1048) * ex166 + (-u6*x1048 + x1048) * ex132 + (-u6*x1048 + x1048) * ex99 + (-u6*x88 - u6*x90 - u6*x92 - u6*x94 - u6*x96 - u6*x98 + x88 + x90 + x92 + x94 + x96 + x98) * bd3 + (1 - u6) * ex98 + (-u6*x1048 + x1048) * ex97 + (1 - u6) * ex96 + (-u6*x1048 + x1048) * ex95 + (1 - u6) * ex94 + (-u6*x1048 + x1048) * ex93 + (1 - u6) * ex92 + (-u6*x1048 + x1048) * ex91 + (1 - u6) * ex90 + (-u6*x1048 + x1048) * ex89 + (1 - u6) * ex88 + (-6 + 6*u6) * ex87

/-- damped momentum balance z -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 35) + ((n 34) + ((n 33) + ((n 32) + ((n 30) + (n 31)))))) = (((1:ℝ) - (u 6)) * (((s 35) + ((s 34) + ((s 33) + ((s 32) + ((s 30) + (s 31)))))) - ((u 0) * ((u 5) * (6:ℝ)))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 6 46 rfl rfl), ← (Graph.state wf s u 35 rfl), ← (Graph.state wf s u 34 rfl), ← (Graph.state wf s u 33 rfl), ← (Graph.state wf s u 32 rfl), ← (Graph.state wf s u 30 rfl), ← (Graph.state wf s u 31 rfl), ← (Graph.input wf s u 0 40 rfl rfl), ← (Graph.input wf s u 5 45 rfl rfl)]
  exact core5 (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 40) (g.valR s u 45) (g.valR s u 46) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 131) (g.valR s u 132) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 270) (g.valR s u 271) (g.valR s u 272) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 340) (g.valR s u 341) (g.valR s u 342) (g.valR s u 373) (g.valR s u 374) (g.valR s u 407) (g.valR s u 408) (g.valR s u 409) (g.valR s u 440) (g.valR s u 441) (g.valR s u 474) (g.valR s u 475) (g.valR s u 476) (g.valR s u 507) (g.valR s u 508) (g.valR s u 539) (g.valR s u 540) (g.valR s u 551) (g.valR s u 552) (g.valR s u 553) (g.valR s u 554) (g.valR s u 555) (g.valR s u 659) (g.valR s u 662) (g.valR s u 665) (g.valR s u 668) (g.valR s u 671) (g.valR s u 984) (g.valR s u 986) (g.valR s u 987) (g.valR s u 989) (g.valR s u 990) (g.valR s u 992) (g.valR s u 993) (g.valR s u 994) (g.valR s u 996) (g.valR s u 998) (g.valR s u 999) (g.valR s u 1001) (g.valR s u 1002) (g.valR s u 1004) (g.valR s u 1005) (g.valR s u 1007) (g.valR s u 1008) (g.valR s u 1009) (g.valR s u 1011) (g.valR s u 1012) (g.valR s u 1014) (g.valR s u 1015) (g.valR s u 1017) (g.valR s u 1018) (g.valR s u 1019) (g.valR s u 1021) (g.valR s u 1022) (g.valR s u 1024) (g.valR s u 1025) (g.valR s u 1027) (g.valR s u 1028) (g.valR s u 1029) (g.valR s u 1031) (g.valR s u 1032) (g.valR s u 1033) (g.valR s u 1034) (g.valR s u 1036) (g.valR s u 1037) (g.valR s u 1038) (g.valR s u 1040) (g.valR s u 1041) (g.valR s u 1042) (g.valR s u 1043) (g.valR s u 1044) (g.valR s u 1046) (g.valR s u 1047) (g.valR s u 1048) (g.valR s u 1049) (g.valR s u 1062) (g.valR s u 1063) (g.valR s u 1064) (g.valR s u 1065) (g.valR s u 1066) (g.valR s u 1067) (g.valR s u 1071) _ _ _ _ _ (1:ℝ) _ _ _ _ _ _ (6:ℝ) _ _ _ _ (Graph.row wf s u 40 87 (.bin .mul 40 45) rfl rfl) (Graph.row wf s u 41 88 (.bin .sub 30 87) rfl rfl) (Graph.row wf s u 42 89 (.bin .mul 40 88) rfl rfl) (Graph.row wf s u 43 90 (.bin .sub 31 87) rfl rfl) (Graph.row wf s u 44 91 (.bin .mul 40 90) rfl rfl) (Graph.row wf s u 45 92 (.bin .sub 32 87) rfl rfl) (Graph.row wf s u 46 93 (.bin .mul 40 92) rfl rfl) (Graph.row wf s u 47 94 (.bin .sub 33 87) rfl rfl) (Graph.row wf s u 48 95 (.bin .mul 40 94) rfl rfl) (Graph.row wf s u 49 96 (.bin .sub 34 87) rfl rfl) (Graph.row wf s u 50 97 (.bin .mul 40 96) rfl rfl) (Graph.row wf s u 51 98 (.bin .sub 35 87) rfl rfl) (Graph.row wf s u 52 99 (.bin .mul 40 98) rfl rfl) (Graph.row wf s u 85 132 (.una .neg 131) rfl rfl) (Graph.row wf s u 119 166 (.bin .add 131 165) rfl rfl) (Graph.row wf s u 120 167 (.una .neg 165) rfl rfl) (Graph.row wf s u 154 201 (.bin .add 166 200) rfl rfl) (Graph.row wf s u 155 202 (.una .neg 200) rfl rfl) (Graph.row wf s u 189 236 (.bin .add 132 235) rfl rfl) (Graph.row wf s u 190 237 (.bin .sub 167 235) rfl rfl) (Graph.row wf s u 224 271 (.bin .add 201 270) rfl rfl) (Graph.row wf s u 225 272 (.una .neg 270) rfl rfl) (Graph.row wf s u 259 306 (.bin .add 236 305) rfl rfl) (Graph.row wf s u 260 307 (.bin .sub 272 305) rfl rfl) (Graph.row wf s u 294 341 (.bin .add 306 340) rfl rfl) (Graph.row wf s u 295 342 (.bin .sub 202 340) rfl rfl) (Graph.row wf s u 327 374 (.bin .add 341 373) rfl rfl) (Graph.row wf s u 361 408 (.bin .add 307 407) rfl rfl) (Graph.row wf s u 362 409 (.bin .sub 342 407) rfl rfl) (Graph.row wf s u 394 441 (.bin .add 408 440) rfl rfl) (Graph.row wf s u 428 475 (.bin .add 237 474) rfl rfl) (Graph.row wf s u 429 476 (.bin .sub 409 474) rfl rfl) (Graph.row wf s u 461 508 (.bin .add 475 507) rfl rfl) (Graph.row wf s u 493 540 (.bin .add 476 539) rfl rfl) (Graph.row wf s u 504 551 (.bin .add 89 271) rfl rfl) (Graph.row wf s u 505 552 (.bin .add 91 374) rfl rfl) (Graph.row wf s u 506 553 (.bin .add 93 441) rfl rfl) (Graph.row wf s u 507 554 (.bin .add 95 508) rfl rfl) (Graph.row wf s u 508 555 (.bin .add 97 540) rfl rfl) (Graph.row wf s u 612 659 (.una .neg 373) rfl rfl) (Graph.row wf s u 615 662 (.bin .sub 659 440) rfl rfl) (Graph.row wf s u 618 665 (.bin .sub 662 507) rfl rfl) (Graph.row wf s u 621 668 (.bin .sub 665 539) rfl rfl) (Graph.row wf s u 624 671 (.bin .add 99 668) rfl rfl) (Graph.row wf s u 940 987 (.bin .add 984 986) rfl rfl) (Graph.row wf s u 943 990 (.bin .add 987 989) rfl rfl) (Graph.row wf s u 946 993 (.bin .add 990 992) rfl rfl) (Graph.row wf s u 947 994 (.bin .add 551 993) rfl rfl) (Graph.row wf s u 949 996 (.una .neg 984) rfl rfl) (Graph.row wf s u 952 999 (.bin .add 996 998) rfl rfl) (Graph.row wf s u 955 1002 (.bin .add 999 1001) rfl rfl) (Graph.row wf s u 958 1005 (.bin .add 1002 1004) rfl rfl) (Graph.row wf s u 961 1008 (.bin .add 1005 1007) rfl rfl) (Graph.row wf s u 962 1009 (.bin .add 552 1008) rfl rfl) (Graph.row wf s u 964 1011 (.una .neg 992) rfl rfl) (Graph.row wf s u 965 1012 (.bin .sub 1011 1001) rfl rfl) (Graph.row wf s u 968 1015 (.bin .add 1012 1014) rfl rfl) (Graph.row wf s u 971 1018 (.bin .add 1015 1017) rfl rfl) (Graph.row wf s u 972 1019 (.bin .add 553 1018) rfl rfl) (Graph.row wf s u 974 1021 (.una .neg 986) rfl rfl) (Graph.row wf s u 975 1022 (.bin .sub 1021 998) rfl rfl) (Graph.row wf s u 978 1025 (.bin .add 1022 1024) rfl rfl) (Graph.row wf s u 981 1028 (.bin .add 1025 1027) rfl rfl) (Graph.row wf s u 982 1029 (.bin .add 554 1028) rfl rfl) (Graph.row wf s u 984 1031 (.una .neg 989) rfl rfl) (Graph.row wf s u 985 1032 (.bin .sub 1031 1004) rfl rfl) (Graph.row wf s u 986 1033 (.bin .sub 1032 1014) rfl rfl) (Graph.row wf s u 987 1034 (.bin .sub 1033 1024) rfl rfl) (Graph.row wf s u 990 1037 (.bin .add 1034 1036) rfl rfl) (Graph.row wf s u 991 1038 (.bin .add 555 1037) rfl rfl) (Graph.row wf s u 993 1040 (.una .neg 1007) rfl rfl) (Graph.row wf s u 994 1041 (.bin .sub 1040 1017) rfl rfl) (Graph.row wf s u 995 1042 (.bin .sub 1041 1027) rfl rfl) (Graph.row wf s u 996 1043 (.bin .sub 1042 1036) rfl rfl) (Graph.row wf s u 997 1044 (.bin .add 671 1043) rfl rfl) (Graph.row wf s u 999 1046 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1000 1047 (.bin .sub 1046 46) rfl rfl) (Graph.row wf s u 1001 1048 (.una .rcp 40) rfl rfl) (Graph.row wf s u 1002 1049 (.bin .mul 1047 1048) rfl rfl) (Graph.row wf s u 1015 1062 (.bin .mul 994 1049) rfl rfl) (Graph.row wf s u 1016 1063 (.bin .mul 1009 1049) rfl rfl) (Graph.row wf s u 1017 1064 (.bin .mul 1019 1049) rfl rfl) (Graph.row wf s u 1018 1065 (.bin .mul 1029 1049) rfl rfl) (Graph.row wf s u 1019 1066 (.bin .mul 1038 1049) rfl rfl) (Graph.row wf s u 1020 1067 (.bin .mul 1044 1049) rfl rfl) (Graph.row wf s u 1024 1071 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 72 ⟨.ge, 40, 1071⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core6 (x56 x114 x115 x116 x117 x118 y0 : ℝ)
    (ex56 : x56 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex115 : x115 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex116 : x116 = (max x114 x115))
    (ex117 : x117 = (x56 + x116))
    (ex118 : x118 = √x117)
    (ey0 : y0 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    : y0 ≤ x118 := by
  have bd0 : 0 ≤ x116 := by rw [ex116]; exact (by norm_num [ex115] : (0:ℝ) ≤ x115).trans (le_max_right x114 x115)
  have bd1 : x56 ≤ x117 := by rw [ex117]; exact le_add_of_nonneg_right bd0
  have hlo : y0 ^ 2 ≤ x56 := by norm_num [ey0, ex56]
  have hn : 0 ≤ y0 := by norm_num [ey0]
  rw [ex118]
  exact (Real.sqrt_sq hn).symm.trans_le (Real.sqrt_le_sqrt (hlo.trans bd1))

/-- distance floor sweep 1 -/
def Fact6 (s u n : Nat → ℝ) : Prop := (1/32:ℝ) ≤ (n 36)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 56) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (1/32:ℝ) (Graph.row wf s u 9 56 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 68 115 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 69 116 (.bin .max 114 115) rfl rfl) (Graph.row wf s u 70 117 (.bin .add 56 116) rfl rfl) (Graph.row wf s u 71 118 (.una .sqrt 117) rfl rfl) (by norm_num)

theorem core7 (u0 u1 u4 x47 x48 x52 x53 x57 x58 x61 x62 x63 x64 x115 x118 x119 x120 x121 x1071 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex47 : x47 = (u0 * u0))
    (ex48 : x48 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex52 : x52 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex53 : x53 = ((2001599834386887:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ex57 : x57 = x47⁻¹)
    (ex58 : x58 = (u1 * x57))
    (ex61 : x61 = (x52 + x58))
    (ex62 : x62 = x61⁻¹)
    (ex63 : x63 = (u4 * x53))
    (ex64 : x64 = (x62 * x63))
    (ex115 : x115 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex119 : x119 = (x118 - x48))
    (ex120 : x120 = (-x119))
    (ex121 : x121 = (x64 * x120))
    (ex1071 : x1071 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g72 : x1071 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g74 : x115 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u0))
    (ey1 : y1 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u1 + y2))
    (ey4 : y4 = (x121 * y3))
    (ey5 : y5 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey6 : y6 = ((2001599834386887:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ey7 : y7 = (u4 * y6))
    (ey8 : y8 = (y5 - x118))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y7 * y9))
    : y4 = y10 := by
  have bd0 : (1/32:ℝ) ≤ u0 := by linear_combination g72 - ex1071
  have bd1 : 0 ≤ (1/32:ℝ) := by norm_num
  have bd2 : 0 ≤ u0 := bd1.trans bd0
  have bd3 : (1/1024:ℝ) = (1/32:ℝ) * (1/32:ℝ) := by norm_num
  have bd4 : (1/1024:ℝ) ≤ x47 := bd3.trans_le ((mul_le_mul bd0 bd0 bd1 bd2).trans_eq ex47.symm)
  have bd5 : 0 < (1/1024:ℝ) := by norm_num
  have bd6 : 0 < x47 := lt_of_lt_of_le bd5 bd4
  have bd7 : (8:ℝ) ≤ x52 := by rw [ex52]; norm_num
  have bd8 : (0:ℝ) ≤ u1 := by linear_combination g74 - ex115
  have bd9 : 0 ≤ (1/1024:ℝ) := by norm_num
  have bd10 : 0 ≤ x47 := bd9.trans bd4
  have bd11 : 0 ≤ x57 := by rw [ex57]; exact inv_nonneg.mpr bd10
  have bd12 : 0 ≤ (0:ℝ) := by norm_num
  have bd13 : (0:ℝ) = (0:ℝ) * (0:ℝ) := by norm_num
  have bd14 : (0:ℝ) ≤ x58 := bd13.trans_le ((mul_le_mul bd8 bd11 bd12 bd8).trans_eq ex58.symm)
  have bd15 : (8:ℝ) = (8:ℝ) + (0:ℝ) := by norm_num
  have bd16 : (8:ℝ) ≤ x61 := bd15.trans_le ((add_le_add bd7 bd14).trans_eq ex61.symm)
  have bd17 : 0 < (8:ℝ) := by norm_num
  have bd18 : 0 < x61 := lt_of_lt_of_le bd17 bd16
  have bd19 : x47 * x58 = u1 := by rw [ex58, ex57]; field_simp [bd6.ne'] <;> ring
  have bd20 : x61 * x47 = u1 + x52 * x47 := by rw [ex61]; linear_combination bd19
  have bd21 : (u1 + x52 * x47) * x62 = x47 := by rw [← bd20, ex62, mul_right_comm, mul_inv_cancel₀ bd18.ne', one_mul]
  have bd22 : y4 - y10 = (10007999171934435/72057594037927936*u4 - 2001599834386887/9007199254740992*u4*x118) * ((u1 + x52 * x47) * x62 - x47) + (0) * (x47 * x58 - u1) := by norm_num [ey10, ey9, ey8, ey7, ey6, ey5, ey4, ey3, ey2, ey1, ey0, ex121, ex120, ex119, ex64, ex63, ex53, ex52, ex48, ex47] <;> ring
  apply sub_eq_zero.mp
  rw [bd22, bd21, bd19]
  ring

/-- edge compliance residual sweep 1 -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 37) * ((u 1) + (((u 0) * (u 0)) * (8:ℝ)))) = (((u 4) * (2001599834386887/9007199254740992:ℝ)) * (((u 0) * (u 0)) * ((5/8:ℝ) - (n 36))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 1 41 rfl rfl), ← (Graph.input wf s u 0 40 rfl rfl), ← (Graph.input wf s u 4 44 rfl rfl)]
  exact core7 (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 47) (g.valR s u 48) (g.valR s u 52) (g.valR s u 53) (g.valR s u 57) (g.valR s u 58) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 115) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 1071) _ (8:ℝ) _ _ _ (5/8:ℝ) (2001599834386887/9007199254740992:ℝ) _ _ _ _ (Graph.row wf s u 0 47 (.bin .mul 40 40) rfl rfl) (Graph.row wf s u 1 48 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (Graph.row wf s u 5 52 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 6 53 (.lit 0x3fcc71c71c71c71c (2001599834386887) 9007199254740992) rfl rfl) (Graph.row wf s u 10 57 (.una .rcp 47) rfl rfl) (Graph.row wf s u 11 58 (.bin .mul 41 57) rfl rfl) (Graph.row wf s u 14 61 (.bin .add 52 58) rfl rfl) (Graph.row wf s u 15 62 (.una .rcp 61) rfl rfl) (Graph.row wf s u 16 63 (.bin .mul 44 53) rfl rfl) (Graph.row wf s u 17 64 (.bin .mul 62 63) rfl rfl) (Graph.row wf s u 68 115 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 72 119 (.bin .sub 118 48) rfl rfl) (Graph.row wf s u 73 120 (.una .neg 119) rfl rfl) (Graph.row wf s u 74 121 (.bin .mul 64 120) rfl rfl) (Graph.row wf s u 1024 1071 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 72 ⟨.ge, 40, 1071⟩ rfl) (h.get 74 ⟨.ge, 41, 115⟩ rfl) rfl (by norm_num) rfl rfl rfl (by norm_num) (by norm_num) rfl rfl rfl rfl

theorem core8 (x56 x115 x567 x568 x569 x570 y0 : ℝ)
    (ex56 : x56 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex115 : x115 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex568 : x568 = (max x567 x115))
    (ex569 : x569 = (x56 + x568))
    (ex570 : x570 = √x569)
    (ey0 : y0 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    : y0 ≤ x570 := by
  have bd0 : 0 ≤ x568 := by rw [ex568]; exact (by norm_num [ex115] : (0:ℝ) ≤ x115).trans (le_max_right x567 x115)
  have bd1 : x56 ≤ x569 := by rw [ex569]; exact le_add_of_nonneg_right bd0
  have hlo : y0 ^ 2 ≤ x56 := by norm_num [ey0, ex56]
  have hn : 0 ≤ y0 := by norm_num [ey0]
  rw [ex570]
  exact (Real.sqrt_sq hn).symm.trans_le (Real.sqrt_le_sqrt (hlo.trans bd1))

/-- distance floor sweep 2 -/
def Fact8 (s u n : Nat → ℝ) : Prop := (1/32:ℝ) ≤ (n 38)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 56) (g.valR s u 115) (g.valR s u 567) (g.valR s u 568) (g.valR s u 569) (g.valR s u 570) (1/32:ℝ) (Graph.row wf s u 9 56 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 68 115 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 521 568 (.bin .max 567 115) rfl rfl) (Graph.row wf s u 522 569 (.bin .add 56 568) rfl rfl) (Graph.row wf s u 523 570 (.una .sqrt 569) rfl rfl) (by norm_num)

theorem core9 (u0 u1 u4 x47 x48 x52 x53 x57 x58 x61 x62 x63 x64 x115 x121 x570 x571 x572 x573 x574 x575 x1071 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex47 : x47 = (u0 * u0))
    (ex48 : x48 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex52 : x52 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex53 : x53 = ((2001599834386887:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ex57 : x57 = x47⁻¹)
    (ex58 : x58 = (u1 * x57))
    (ex61 : x61 = (x52 + x58))
    (ex62 : x62 = x61⁻¹)
    (ex63 : x63 = (u4 * x53))
    (ex64 : x64 = (x62 * x63))
    (ex115 : x115 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex571 : x571 = (x570 - x48))
    (ex572 : x572 = (-x571))
    (ex573 : x573 = (x58 * x121))
    (ex574 : x574 = (x572 - x573))
    (ex575 : x575 = (x64 * x574))
    (ex1071 : x1071 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g72 : x1071 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g74 : x115 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u0))
    (ey1 : y1 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u1 + y2))
    (ey4 : y4 = (x575 * y3))
    (ey5 : y5 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey6 : y6 = ((2001599834386887:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ey7 : y7 = (u4 * y6))
    (ey8 : y8 = (y5 - x570))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (x121 * u1))
    (ey11 : y11 = (y9 - y10))
    (ey12 : y12 = (y7 * y11))
    : y4 = y12 := by
  have bd0 : (1/32:ℝ) ≤ u0 := by linear_combination g72 - ex1071
  have bd1 : 0 ≤ (1/32:ℝ) := by norm_num
  have bd2 : 0 ≤ u0 := bd1.trans bd0
  have bd3 : (1/1024:ℝ) = (1/32:ℝ) * (1/32:ℝ) := by norm_num
  have bd4 : (1/1024:ℝ) ≤ x47 := bd3.trans_le ((mul_le_mul bd0 bd0 bd1 bd2).trans_eq ex47.symm)
  have bd5 : 0 < (1/1024:ℝ) := by norm_num
  have bd6 : 0 < x47 := lt_of_lt_of_le bd5 bd4
  have bd7 : (8:ℝ) ≤ x52 := by rw [ex52]; norm_num
  have bd8 : (0:ℝ) ≤ u1 := by linear_combination g74 - ex115
  have bd9 : 0 ≤ (1/1024:ℝ) := by norm_num
  have bd10 : 0 ≤ x47 := bd9.trans bd4
  have bd11 : 0 ≤ x57 := by rw [ex57]; exact inv_nonneg.mpr bd10
  have bd12 : 0 ≤ (0:ℝ) := by norm_num
  have bd13 : (0:ℝ) = (0:ℝ) * (0:ℝ) := by norm_num
  have bd14 : (0:ℝ) ≤ x58 := bd13.trans_le ((mul_le_mul bd8 bd11 bd12 bd8).trans_eq ex58.symm)
  have bd15 : (8:ℝ) = (8:ℝ) + (0:ℝ) := by norm_num
  have bd16 : (8:ℝ) ≤ x61 := bd15.trans_le ((add_le_add bd7 bd14).trans_eq ex61.symm)
  have bd17 : 0 < (8:ℝ) := by norm_num
  have bd18 : 0 < x61 := lt_of_lt_of_le bd17 bd16
  have bd19 : x47 * x58 = u1 := by rw [ex58, ex57]; field_simp [bd6.ne'] <;> ring
  have bd20 : x61 * x47 = u1 + x52 * x47 := by rw [ex61]; linear_combination bd19
  have bd21 : (u1 + x52 * x47) * x62 = x47 := by rw [← bd20, ex62, mul_right_comm, mul_inv_cancel₀ bd18.ne', one_mul]
  have bd22 : y4 - y12 = (10007999171934435/72057594037927936*u4 - 2001599834386887/9007199254740992*u4*x121*x58 - 2001599834386887/9007199254740992*u4*x570) * ((u1 + x52 * x47) * x62 - x47) + (-2001599834386887/9007199254740992*u4*x121) * (x47 * x58 - u1) := by norm_num [ey12, ey11, ey10, ey9, ey8, ey7, ey6, ey5, ey4, ey3, ey2, ey1, ey0, ex575, ex574, ex573, ex572, ex571, ex64, ex63, ex53, ex52, ex48, ex47] <;> ring
  apply sub_eq_zero.mp
  rw [bd22, bd21, bd19]
  ring

/-- edge compliance residual sweep 2 -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((n 39) * ((u 1) + (((u 0) * (u 0)) * (8:ℝ)))) = (((u 4) * (2001599834386887/9007199254740992:ℝ)) * ((((u 0) * (u 0)) * ((5/8:ℝ) - (n 38))) - ((n 37) * (u 1))))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 1 41 rfl rfl), ← (Graph.input wf s u 0 40 rfl rfl), ← (Graph.input wf s u 4 44 rfl rfl)]
  exact core9 (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 47) (g.valR s u 48) (g.valR s u 52) (g.valR s u 53) (g.valR s u 57) (g.valR s u 58) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 115) (g.valR s u 121) (g.valR s u 570) (g.valR s u 571) (g.valR s u 572) (g.valR s u 573) (g.valR s u 574) (g.valR s u 575) (g.valR s u 1071) _ (8:ℝ) _ _ _ (5/8:ℝ) (2001599834386887/9007199254740992:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 47 (.bin .mul 40 40) rfl rfl) (Graph.row wf s u 1 48 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (Graph.row wf s u 5 52 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 6 53 (.lit 0x3fcc71c71c71c71c (2001599834386887) 9007199254740992) rfl rfl) (Graph.row wf s u 10 57 (.una .rcp 47) rfl rfl) (Graph.row wf s u 11 58 (.bin .mul 41 57) rfl rfl) (Graph.row wf s u 14 61 (.bin .add 52 58) rfl rfl) (Graph.row wf s u 15 62 (.una .rcp 61) rfl rfl) (Graph.row wf s u 16 63 (.bin .mul 44 53) rfl rfl) (Graph.row wf s u 17 64 (.bin .mul 62 63) rfl rfl) (Graph.row wf s u 68 115 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 524 571 (.bin .sub 570 48) rfl rfl) (Graph.row wf s u 525 572 (.una .neg 571) rfl rfl) (Graph.row wf s u 526 573 (.bin .mul 58 121) rfl rfl) (Graph.row wf s u 527 574 (.bin .sub 572 573) rfl rfl) (Graph.row wf s u 528 575 (.bin .mul 64 574) rfl rfl) (Graph.row wf s u 1024 1071 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 72 ⟨.ge, 40, 1071⟩ rfl) (h.get 74 ⟨.ge, 41, 115⟩ rfl) rfl (by norm_num) rfl rfl rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl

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
    Fact9 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h⟩

def gPlan : Near.Plan := (.cut [.fwd 47 1029] (40) (79228162514264337593543950336) (.leaf [.fwd 47 1, .fwd 57 1, .fwd 75 25, .fwd 101 2, .fwd 104 2, .fwd 107 8, .fwd 116 17, .fwd 134 2, .fwd 137 2, .fwd 140 28, .fwd 169 2, .fwd 172 2, .fwd 175 28, .fwd 204 2, .fwd 207 2, .fwd 210 28, .fwd 239 2, .fwd 242 2, .fwd 245 28, .fwd 274 2, .fwd 277 2, .fwd 280 28, .fwd 309 2, .fwd 312 2, .fwd 315 28, .fwd 344 2, .fwd 347 2, .fwd 350 25, .fwd 376 2, .fwd 379 2, .fwd 382 28, .fwd 411 2, .fwd 414 2, .fwd 417 25, .fwd 443 2, .fwd 446 2, .fwd 449 28, .fwd 478 2, .fwd 481 2, .fwd 484 25, .fwd 510 2, .fwd 513 2, .fwd 516 530, .fwd 1048 20]) (.leaf [.fwd 47 1, .fwd 57 6, .fwd 64 1, .fwd 66 7, .fwd 74 1, .fwd 573 3, .fwd 577 3, .fwd 597 3, .fwd 601 4, .fwd 622 3, .fwd 626 4, .fwd 647 3, .fwd 651 6, .fwd 672 1, .fwd 690 3, .fwd 694 4, .fwd 715 3, .fwd 719 4, .fwd 740 3, .fwd 744 4, .fwd 765 3, .fwd 769 8, .fwd 794 3, .fwd 798 4, .fwd 819 3, .fwd 823 8, .fwd 848 3, .fwd 852 4, .fwd 873 3, .fwd 877 10, .fwd 904 3, .fwd 908 138, .fwd 1048 20]))
def gStep : StepCert := ⟨100, gPlan, [(0, 877537, 39), (1, 278445, 37), (2, 877537, 39), (3, 877537, 39), (4, 278445, 37), (5, 877537, 39), (6, 877537, 39), (7, 278445, 37), (8, 877537, 39), (9, 877537, 39), (10, 278445, 37), (11, 877537, 39), (12, 442245, 38), (13, 561195, 38), (14, 442245, 38), (15, 442245, 38), (16, 561195, 38), (17, 442245, 38), (18, 553049, 34), (19, 174641, 32), (20, 553049, 34), (21, 553049, 34), (22, 174641, 32), (23, 553049, 34), (24, 553049, 34), (25, 174641, 32), (26, 553049, 34), (27, 553049, 34), (28, 174641, 32), (29, 553049, 34), (30, 277141, 33), (31, 700087, 34), (32, 277141, 33), (33, 277141, 33), (34, 700087, 34), (35, 277141, 33), (36, 99997, 57), (37, 539601, 64), (38, 754391, 49), (39, 125757, 51)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 0, 0), (55, 0, 0), (56, 0, 0), (57, 0, 0), (58, 0, 0), (59, 0, 0), (60, 0, 0), (61, 0, 0), (62, 0, 0), (63, 0, 0), (64, 0, 0), (65, 0, 0), (66, 0, 0), (67, 0, 0), (68, 0, 0), (69, 0, 0), (70, 0, 0), (71, 0, 0), (72, 0, 0), (73, 0, 0), (74, 0, 0), (75, 0, 0), (76, 0, 0), (77, 0, 0), (78, 0, 0), (79, 0, 0), (80, 0, 0), (81, 0, 0), (82, 0, 0), (83, 0, 0), (84, 0, 0), (85, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(877537, 39), (278445, 37), (877537, 39), (877537, 39), (278445, 37), (877537, 39), (877537, 39), (278445, 37), (877537, 39), (877537, 39), (278445, 37), (877537, 39), (442245, 38), (561195, 38), (442245, 38), (442245, 38), (561195, 38), (442245, 38), (553049, 34), (174641, 32), (553049, 34), (553049, 34), (174641, 32), (553049, 34), (553049, 34), (174641, 32), (553049, 34), (553049, 34), (174641, 32), (553049, 34), (277141, 33), (700087, 34), (277141, 33), (277141, 33), (700087, 34), (277141, 33), (99997, 57), (539601, 64), (754391, 49), (125757, 51)], [], 1, [(877537, 39), (278445, 37), (877537, 39), (877537, 39), (278445, 37), (877537, 39), (877537, 39), (278445, 37), (877537, 39), (877537, 39), (278445, 37), (877537, 39), (442245, 38), (561195, 38), (442245, 38), (442245, 38), (561195, 38), (442245, 38), (553049, 34), (174641, 32), (553049, 34), (553049, 34), (174641, 32), (553049, 34), (553049, 34), (174641, 32), (553049, 34), (553049, 34), (174641, 32), (553049, 34), (277141, 33), (700087, 34), (277141, 33), (277141, 33), (700087, 34), (277141, 33), (99997, 57), (539601, 64), (754391, 49), (125757, 51)], []⟩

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
def stepSource : Source := ⟨40, 7, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .state 8,
    .state 9,
    .state 10,
    .state 11,
    .state 12,
    .state 13,
    .state 14,
    .state 15,
    .state 16,
    .state 17,
    .state 18,
    .state 19,
    .state 20,
    .state 21,
    .state 22,
    .state 23,
    .state 24,
    .state 25,
    .state 26,
    .state 27,
    .state 28,
    .state 29,
    .state 30,
    .state 31,
    .state 32,
    .state 33,
    .state 34,
    .state 35,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .bin .mul 36 36,
    .lit 0x3fe4000000000000 (5) 8,
    .lit 0x3fec48c6001f0ac0 (124395540479019) 140737488355328,
    .lit 0x3ff4000000000000 (5) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3fcc71c71c71c71c (2001599834386887) 9007199254740992,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3f50000000000000 (1) 1024,
    .una .rcp 43,
    .bin .mul 37 53,
    .bin .mul 38 53,
    .bin .mul 39 53,
    .bin .add 48 54,
    .una .rcp 57,
    .bin .mul 40 49,
    .bin .mul 58 59,
    .bin .mul 40 50,
    .bin .mul 58 61,
    .bin .add 48 55,
    .una .rcp 63,
    .bin .mul 59 64,
    .bin .add 48 56,
    .una .rcp 66,
    .bin .mul 61 67,
    .bin .mul 40 51,
    .bin .mul 58 69,
    .bin .mul 18 36,
    .bin .mul 19 36,
    .bin .mul 20 36,
    .bin .mul 21 36,
    .bin .mul 22 36,
    .bin .mul 23 36,
    .bin .mul 24 36,
    .bin .mul 25 36,
    .bin .mul 26 36,
    .bin .mul 27 36,
    .bin .mul 28 36,
    .bin .mul 29 36,
    .bin .mul 36 41,
    .bin .sub 30 83,
    .bin .mul 36 84,
    .bin .sub 31 83,
    .bin .mul 36 86,
    .bin .sub 32 83,
    .bin .mul 36 88,
    .bin .sub 33 83,
    .bin .mul 36 90,
    .bin .sub 34 83,
    .bin .mul 36 92,
    .bin .sub 35 83,
    .bin .mul 36 94,
    .bin .sub 0 1,
    .bin .sub 71 72,
    .bin .add 96 97,
    .bin .sub 6 7,
    .bin .sub 77 78,
    .bin .add 99 100,
    .bin .sub 12 13,
    .bin .sub 85 87,
    .bin .add 102 103,
    .bin .mul 98 98,
    .bin .mul 101 101,
    .bin .add 105 106,
    .bin .mul 104 104,
    .bin .add 107 108,
    .bin .sub 109 52,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 110 111,
    .bin .add 52 112,
    .una .sqrt 113,
    .bin .sub 114 44,
    .una .neg 115,
    .bin .mul 60 116,
    .una .rcp 114,
    .bin .mul 117 118,
    .bin .mul 98 119,
    .bin .mul 47 120,
    .una .neg 121,
    .bin .mul 101 119,
    .bin .mul 47 123,
    .una .neg 124,
    .bin .mul 104 119,
    .bin .mul 47 126,
    .una .neg 127,
    .bin .sub 0 3,
    .bin .sub 71 74,
    .bin .add 129 130,
    .bin .sub 6 9,
    .bin .sub 77 80,
    .bin .add 132 133,
    .bin .sub 12 15,
    .bin .sub 85 91,
    .bin .add 135 136,
    .bin .mul 131 131,
    .bin .mul 134 134,
    .bin .add 138 139,
    .bin .mul 137 137,
    .bin .add 140 141,
    .bin .sub 142 52,
    .bin .max 143 111,
    .bin .add 52 144,
    .una .sqrt 145,
    .bin .sub 146 44,
    .una .neg 147,
    .bin .mul 62 148,
    .una .rcp 146,
    .bin .mul 149 150,
    .bin .mul 131 151,
    .bin .mul 47 152,
    .bin .add 121 153,
    .una .neg 153,
    .bin .mul 134 151,
    .bin .mul 47 156,
    .bin .add 124 157,
    .una .neg 157,
    .bin .mul 137 151,
    .bin .mul 47 160,
    .bin .add 127 161,
    .una .neg 161,
    .bin .sub 0 4,
    .bin .sub 71 75,
    .bin .add 164 165,
    .bin .sub 6 10,
    .bin .sub 77 81,
    .bin .add 167 168,
    .bin .sub 12 16,
    .bin .sub 85 93,
    .bin .add 170 171,
    .bin .mul 166 166,
    .bin .mul 169 169,
    .bin .add 173 174,
    .bin .mul 172 172,
    .bin .add 175 176,
    .bin .sub 177 52,
    .bin .max 178 111,
    .bin .add 52 179,
    .una .sqrt 180,
    .bin .sub 181 45,
    .una .neg 182,
    .bin .mul 65 183,
    .una .rcp 181,
    .bin .mul 184 185,
    .bin .mul 166 186,
    .bin .mul 47 187,
    .bin .add 154 188,
    .una .neg 188,
    .bin .mul 169 186,
    .bin .mul 47 191,
    .bin .add 158 192,
    .una .neg 192,
    .bin .mul 172 186,
    .bin .mul 47 195,
    .bin .add 162 196,
    .una .neg 196,
    .bin .sub 1 3,
    .bin .sub 72 74,
    .bin .add 199 200,
    .bin .sub 7 9,
    .bin .sub 78 80,
    .bin .add 202 203,
    .bin .sub 13 15,
    .bin .sub 87 91,
    .bin .add 205 206,
    .bin .mul 201 201,
    .bin .mul 204 204,
    .bin .add 208 209,
    .bin .mul 207 207,
    .bin .add 210 211,
    .bin .sub 212 52,
    .bin .max 213 111,
    .bin .add 52 214,
    .una .sqrt 215,
    .bin .sub 216 45,
    .una .neg 217,
    .bin .mul 65 218,
    .una .rcp 216,
    .bin .mul 219 220,
    .bin .mul 201 221,
    .bin .mul 47 222,
    .bin .add 122 223,
    .bin .sub 155 223,
    .bin .mul 204 221,
    .bin .mul 47 226,
    .bin .add 125 227,
    .bin .sub 159 227,
    .bin .mul 207 221,
    .bin .mul 47 230,
    .bin .add 128 231,
    .bin .sub 163 231,
    .bin .sub 0 2,
    .bin .sub 71 73,
    .bin .add 234 235,
    .bin .sub 6 8,
    .bin .sub 77 79,
    .bin .add 237 238,
    .bin .sub 12 14,
    .bin .sub 85 89,
    .bin .add 240 241,
    .bin .mul 236 236,
    .bin .mul 239 239,
    .bin .add 243 244,
    .bin .mul 242 242,
    .bin .add 245 246,
    .bin .sub 247 52,
    .bin .max 248 111,
    .bin .add 52 249,
    .una .sqrt 250,
    .bin .sub 251 46,
    .una .neg 252,
    .bin .mul 68 253,
    .una .rcp 251,
    .bin .mul 254 255,
    .bin .mul 236 256,
    .bin .mul 47 257,
    .bin .add 189 258,
    .una .neg 258,
    .bin .mul 239 256,
    .bin .mul 47 261,
    .bin .add 193 262,
    .una .neg 262,
    .bin .mul 242 256,
    .bin .mul 47 265,
    .bin .add 197 266,
    .una .neg 266,
    .bin .sub 1 2,
    .bin .sub 72 73,
    .bin .add 269 270,
    .bin .sub 7 8,
    .bin .sub 78 79,
    .bin .add 272 273,
    .bin .sub 13 14,
    .bin .sub 87 89,
    .bin .add 275 276,
    .bin .mul 271 271,
    .bin .mul 274 274,
    .bin .add 278 279,
    .bin .mul 277 277,
    .bin .add 280 281,
    .bin .sub 282 52,
    .bin .max 283 111,
    .bin .add 52 284,
    .una .sqrt 285,
    .bin .sub 286 44,
    .una .neg 287,
    .bin .mul 60 288,
    .una .rcp 286,
    .bin .mul 289 290,
    .bin .mul 271 291,
    .bin .mul 47 292,
    .bin .add 224 293,
    .bin .sub 260 293,
    .bin .mul 274 291,
    .bin .mul 47 296,
    .bin .add 228 297,
    .bin .sub 264 297,
    .bin .mul 277 291,
    .bin .mul 47 300,
    .bin .add 232 301,
    .bin .sub 268 301,
    .bin .sub 1 4,
    .bin .sub 72 75,
    .bin .add 304 305,
    .bin .sub 7 10,
    .bin .sub 78 81,
    .bin .add 307 308,
    .bin .sub 13 16,
    .bin .sub 87 93,
    .bin .add 310 311,
    .bin .mul 306 306,
    .bin .mul 309 309,
    .bin .add 313 314,
    .bin .mul 312 312,
    .bin .add 315 316,
    .bin .sub 317 52,
    .bin .max 318 111,
    .bin .add 52 319,
    .una .sqrt 320,
    .bin .sub 321 44,
    .una .neg 322,
    .bin .mul 70 323,
    .una .rcp 321,
    .bin .mul 324 325,
    .bin .mul 306 326,
    .bin .mul 47 327,
    .bin .add 294 328,
    .bin .sub 190 328,
    .bin .mul 309 326,
    .bin .mul 47 331,
    .bin .add 298 332,
    .bin .sub 194 332,
    .bin .mul 312 326,
    .bin .mul 47 335,
    .bin .add 302 336,
    .bin .sub 198 336,
    .bin .sub 1 5,
    .bin .sub 72 76,
    .bin .add 339 340,
    .bin .sub 7 11,
    .bin .sub 78 82,
    .bin .add 342 343,
    .bin .sub 13 17,
    .bin .sub 87 95,
    .bin .add 345 346,
    .bin .mul 341 341,
    .bin .mul 344 344,
    .bin .add 348 349,
    .bin .mul 347 347,
    .bin .add 350 351,
    .bin .sub 352 52,
    .bin .max 353 111,
    .bin .add 52 354,
    .una .sqrt 355,
    .bin .sub 356 45,
    .una .neg 357,
    .bin .mul 65 358,
    .una .rcp 356,
    .bin .mul 359 360,
    .bin .mul 341 361,
    .bin .mul 47 362,
    .bin .add 329 363,
    .una .neg 363,
    .bin .mul 344 361,
    .bin .mul 47 366,
    .bin .add 333 367,
    .una .neg 367,
    .bin .mul 347 361,
    .bin .mul 47 370,
    .bin .add 337 371,
    .una .neg 371,
    .bin .sub 2 4,
    .bin .sub 73 75,
    .bin .add 374 375,
    .bin .sub 8 10,
    .bin .sub 79 81,
    .bin .add 377 378,
    .bin .sub 14 16,
    .bin .sub 89 93,
    .bin .add 380 381,
    .bin .mul 376 376,
    .bin .mul 379 379,
    .bin .add 383 384,
    .bin .mul 382 382,
    .bin .add 385 386,
    .bin .sub 387 52,
    .bin .max 388 111,
    .bin .add 52 389,
    .una .sqrt 390,
    .bin .sub 391 45,
    .una .neg 392,
    .bin .mul 65 393,
    .una .rcp 391,
    .bin .mul 394 395,
    .bin .mul 376 396,
    .bin .mul 47 397,
    .bin .add 295 398,
    .bin .sub 330 398,
    .bin .mul 379 396,
    .bin .mul 47 401,
    .bin .add 299 402,
    .bin .sub 334 402,
    .bin .mul 382 396,
    .bin .mul 47 405,
    .bin .add 303 406,
    .bin .sub 338 406,
    .bin .sub 2 5,
    .bin .sub 73 76,
    .bin .add 409 410,
    .bin .sub 8 11,
    .bin .sub 79 82,
    .bin .add 412 413,
    .bin .sub 14 17,
    .bin .sub 89 95,
    .bin .add 415 416,
    .bin .mul 411 411,
    .bin .mul 414 414,
    .bin .add 418 419,
    .bin .mul 417 417,
    .bin .add 420 421,
    .bin .sub 422 52,
    .bin .max 423 111,
    .bin .add 52 424,
    .una .sqrt 425,
    .bin .sub 426 44,
    .una .neg 427,
    .bin .mul 62 428,
    .una .rcp 426,
    .bin .mul 429 430,
    .bin .mul 411 431,
    .bin .mul 47 432,
    .bin .add 399 433,
    .bin .sub 365 433,
    .bin .mul 414 431,
    .bin .mul 47 436,
    .bin .add 403 437,
    .bin .sub 369 437,
    .bin .mul 417 431,
    .bin .mul 47 440,
    .bin .add 407 441,
    .bin .sub 373 441,
    .bin .sub 3 4,
    .bin .sub 74 75,
    .bin .add 444 445,
    .bin .sub 9 10,
    .bin .sub 80 81,
    .bin .add 447 448,
    .bin .sub 15 16,
    .bin .sub 91 93,
    .bin .add 450 451,
    .bin .mul 446 446,
    .bin .mul 449 449,
    .bin .add 453 454,
    .bin .mul 452 452,
    .bin .add 455 456,
    .bin .sub 457 52,
    .bin .max 458 111,
    .bin .add 52 459,
    .una .sqrt 460,
    .bin .sub 461 44,
    .una .neg 462,
    .bin .mul 60 463,
    .una .rcp 461,
    .bin .mul 464 465,
    .bin .mul 446 466,
    .bin .mul 47 467,
    .bin .add 225 468,
    .bin .sub 400 468,
    .bin .mul 449 466,
    .bin .mul 47 471,
    .bin .add 229 472,
    .bin .sub 404 472,
    .bin .mul 452 466,
    .bin .mul 47 475,
    .bin .add 233 476,
    .bin .sub 408 476,
    .bin .sub 3 5,
    .bin .sub 74 76,
    .bin .add 479 480,
    .bin .sub 9 11,
    .bin .sub 80 82,
    .bin .add 482 483,
    .bin .sub 15 17,
    .bin .sub 91 95,
    .bin .add 485 486,
    .bin .mul 481 481,
    .bin .mul 484 484,
    .bin .add 488 489,
    .bin .mul 487 487,
    .bin .add 490 491,
    .bin .sub 492 52,
    .bin .max 493 111,
    .bin .add 52 494,
    .una .sqrt 495,
    .bin .sub 496 46,
    .una .neg 497,
    .bin .mul 68 498,
    .una .rcp 496,
    .bin .mul 499 500,
    .bin .mul 481 501,
    .bin .mul 47 502,
    .bin .add 469 503,
    .bin .sub 435 503,
    .bin .mul 484 501,
    .bin .mul 47 506,
    .bin .add 473 507,
    .bin .sub 439 507,
    .bin .mul 487 501,
    .bin .mul 47 510,
    .bin .add 477 511,
    .bin .sub 443 511,
    .bin .sub 4 5,
    .bin .sub 75 76,
    .bin .add 514 515,
    .bin .sub 10 11,
    .bin .sub 81 82,
    .bin .add 517 518,
    .bin .sub 16 17,
    .bin .sub 93 95,
    .bin .add 520 521,
    .bin .mul 516 516,
    .bin .mul 519 519,
    .bin .add 523 524,
    .bin .mul 522 522,
    .bin .add 525 526,
    .bin .sub 527 52,
    .bin .max 528 111,
    .bin .add 52 529,
    .una .sqrt 530,
    .bin .sub 531 44,
    .una .neg 532,
    .bin .mul 60 533,
    .una .rcp 531,
    .bin .mul 534 535,
    .bin .mul 516 536,
    .bin .mul 47 537,
    .bin .add 470 538,
    .bin .sub 505 538,
    .bin .mul 519 536,
    .bin .mul 47 541,
    .bin .add 474 542,
    .bin .sub 509 542,
    .bin .mul 522 536,
    .bin .mul 47 545,
    .bin .add 478 546,
    .bin .sub 513 546,
    .bin .add 71 259,
    .bin .add 72 364,
    .bin .add 73 434,
    .bin .add 74 504,
    .bin .add 75 539,
    .bin .add 76 540,
    .bin .add 77 263,
    .bin .add 78 368,
    .bin .add 79 438,
    .bin .add 80 508,
    .bin .add 81 543,
    .bin .add 82 544,
    .bin .add 85 267,
    .bin .add 87 372,
    .bin .add 89 442,
    .bin .add 91 512,
    .bin .add 93 547,
    .bin .add 95 548,
    .bin .sub 549 550,
    .bin .add 96 567,
    .bin .sub 555 556,
    .bin .add 99 569,
    .bin .sub 561 562,
    .bin .add 102 571,
    .bin .mul 568 568,
    .bin .mul 570 570,
    .bin .add 573 574,
    .bin .mul 572 572,
    .bin .add 575 576,
    .bin .sub 577 52,
    .bin .max 578 111,
    .bin .add 52 579,
    .una .sqrt 580,
    .bin .sub 581 44,
    .una .neg 582,
    .bin .mul 54 117,
    .bin .sub 583 584,
    .bin .mul 60 585,
    .una .rcp 581,
    .bin .mul 586 587,
    .bin .mul 568 588,
    .bin .mul 47 589,
    .una .neg 590,
    .bin .mul 570 588,
    .bin .mul 47 592,
    .una .neg 593,
    .bin .mul 572 588,
    .bin .mul 47 595,
    .una .neg 596,
    .bin .sub 549 552,
    .bin .add 129 598,
    .bin .sub 555 558,
    .bin .add 132 600,
    .bin .sub 561 564,
    .bin .add 135 602,
    .bin .mul 599 599,
    .bin .mul 601 601,
    .bin .add 604 605,
    .bin .mul 603 603,
    .bin .add 606 607,
    .bin .sub 608 52,
    .bin .max 609 111,
    .bin .add 52 610,
    .una .sqrt 611,
    .bin .sub 612 44,
    .una .neg 613,
    .bin .mul 54 149,
    .bin .sub 614 615,
    .bin .mul 62 616,
    .una .rcp 612,
    .bin .mul 617 618,
    .bin .mul 599 619,
    .bin .mul 47 620,
    .bin .add 590 621,
    .una .neg 621,
    .bin .mul 601 619,
    .bin .mul 47 624,
    .bin .add 593 625,
    .una .neg 625,
    .bin .mul 603 619,
    .bin .mul 47 628,
    .bin .add 596 629,
    .una .neg 629,
    .bin .sub 549 553,
    .bin .add 164 632,
    .bin .sub 555 559,
    .bin .add 167 634,
    .bin .sub 561 565,
    .bin .add 170 636,
    .bin .mul 633 633,
    .bin .mul 635 635,
    .bin .add 638 639,
    .bin .mul 637 637,
    .bin .add 640 641,
    .bin .sub 642 52,
    .bin .max 643 111,
    .bin .add 52 644,
    .una .sqrt 645,
    .bin .sub 646 45,
    .una .neg 647,
    .bin .mul 55 184,
    .bin .sub 648 649,
    .bin .mul 65 650,
    .una .rcp 646,
    .bin .mul 651 652,
    .bin .mul 633 653,
    .bin .mul 47 654,
    .bin .add 622 655,
    .una .neg 655,
    .bin .mul 635 653,
    .bin .mul 47 658,
    .bin .add 626 659,
    .una .neg 659,
    .bin .mul 637 653,
    .bin .mul 47 662,
    .bin .add 630 663,
    .una .neg 663,
    .bin .sub 550 552,
    .bin .add 199 666,
    .bin .sub 556 558,
    .bin .add 202 668,
    .bin .sub 562 564,
    .bin .add 205 670,
    .bin .mul 667 667,
    .bin .mul 669 669,
    .bin .add 672 673,
    .bin .mul 671 671,
    .bin .add 674 675,
    .bin .sub 676 52,
    .bin .max 677 111,
    .bin .add 52 678,
    .una .sqrt 679,
    .bin .sub 680 45,
    .una .neg 681,
    .bin .mul 55 219,
    .bin .sub 682 683,
    .bin .mul 65 684,
    .una .rcp 680,
    .bin .mul 685 686,
    .bin .mul 667 687,
    .bin .mul 47 688,
    .bin .add 591 689,
    .bin .sub 623 689,
    .bin .mul 669 687,
    .bin .mul 47 692,
    .bin .add 594 693,
    .bin .sub 627 693,
    .bin .mul 671 687,
    .bin .mul 47 696,
    .bin .add 597 697,
    .bin .sub 631 697,
    .bin .sub 549 551,
    .bin .add 234 700,
    .bin .sub 555 557,
    .bin .add 237 702,
    .bin .sub 561 563,
    .bin .add 240 704,
    .bin .mul 701 701,
    .bin .mul 703 703,
    .bin .add 706 707,
    .bin .mul 705 705,
    .bin .add 708 709,
    .bin .sub 710 52,
    .bin .max 711 111,
    .bin .add 52 712,
    .una .sqrt 713,
    .bin .sub 714 46,
    .una .neg 715,
    .bin .mul 56 254,
    .bin .sub 716 717,
    .bin .mul 68 718,
    .una .rcp 714,
    .bin .mul 719 720,
    .bin .mul 701 721,
    .bin .mul 47 722,
    .bin .add 656 723,
    .una .neg 723,
    .bin .mul 703 721,
    .bin .mul 47 726,
    .bin .add 660 727,
    .una .neg 727,
    .bin .mul 705 721,
    .bin .mul 47 730,
    .bin .add 664 731,
    .una .neg 731,
    .bin .sub 550 551,
    .bin .add 269 734,
    .bin .sub 556 557,
    .bin .add 272 736,
    .bin .sub 562 563,
    .bin .add 275 738,
    .bin .mul 735 735,
    .bin .mul 737 737,
    .bin .add 740 741,
    .bin .mul 739 739,
    .bin .add 742 743,
    .bin .sub 744 52,
    .bin .max 745 111,
    .bin .add 52 746,
    .una .sqrt 747,
    .bin .sub 748 44,
    .una .neg 749,
    .bin .mul 54 289,
    .bin .sub 750 751,
    .bin .mul 60 752,
    .una .rcp 748,
    .bin .mul 753 754,
    .bin .mul 735 755,
    .bin .mul 47 756,
    .bin .add 690 757,
    .bin .sub 725 757,
    .bin .mul 737 755,
    .bin .mul 47 760,
    .bin .add 694 761,
    .bin .sub 729 761,
    .bin .mul 739 755,
    .bin .mul 47 764,
    .bin .add 698 765,
    .bin .sub 733 765,
    .bin .sub 550 553,
    .bin .add 304 768,
    .bin .sub 556 559,
    .bin .add 307 770,
    .bin .sub 562 565,
    .bin .add 310 772,
    .bin .mul 769 769,
    .bin .mul 771 771,
    .bin .add 774 775,
    .bin .mul 773 773,
    .bin .add 776 777,
    .bin .sub 778 52,
    .bin .max 779 111,
    .bin .add 52 780,
    .una .sqrt 781,
    .bin .sub 782 44,
    .una .neg 783,
    .bin .mul 54 324,
    .bin .sub 784 785,
    .bin .mul 70 786,
    .una .rcp 782,
    .bin .mul 787 788,
    .bin .mul 769 789,
    .bin .mul 47 790,
    .bin .add 758 791,
    .bin .sub 657 791,
    .bin .mul 771 789,
    .bin .mul 47 794,
    .bin .add 762 795,
    .bin .sub 661 795,
    .bin .mul 773 789,
    .bin .mul 47 798,
    .bin .add 766 799,
    .bin .sub 665 799,
    .bin .sub 550 554,
    .bin .add 339 802,
    .bin .sub 556 560,
    .bin .add 342 804,
    .bin .sub 562 566,
    .bin .add 345 806,
    .bin .mul 803 803,
    .bin .mul 805 805,
    .bin .add 808 809,
    .bin .mul 807 807,
    .bin .add 810 811,
    .bin .sub 812 52,
    .bin .max 813 111,
    .bin .add 52 814,
    .una .sqrt 815,
    .bin .sub 816 45,
    .una .neg 817,
    .bin .mul 55 359,
    .bin .sub 818 819,
    .bin .mul 65 820,
    .una .rcp 816,
    .bin .mul 821 822,
    .bin .mul 803 823,
    .bin .mul 47 824,
    .bin .add 792 825,
    .una .neg 825,
    .bin .mul 805 823,
    .bin .mul 47 828,
    .bin .add 796 829,
    .una .neg 829,
    .bin .mul 807 823,
    .bin .mul 47 832,
    .bin .add 800 833,
    .una .neg 833,
    .bin .sub 551 553,
    .bin .add 374 836,
    .bin .sub 557 559,
    .bin .add 377 838,
    .bin .sub 563 565,
    .bin .add 380 840,
    .bin .mul 837 837,
    .bin .mul 839 839,
    .bin .add 842 843,
    .bin .mul 841 841,
    .bin .add 844 845,
    .bin .sub 846 52,
    .bin .max 847 111,
    .bin .add 52 848,
    .una .sqrt 849,
    .bin .sub 850 45,
    .una .neg 851,
    .bin .mul 55 394,
    .bin .sub 852 853,
    .bin .mul 65 854,
    .una .rcp 850,
    .bin .mul 855 856,
    .bin .mul 837 857,
    .bin .mul 47 858,
    .bin .add 759 859,
    .bin .sub 793 859,
    .bin .mul 839 857,
    .bin .mul 47 862,
    .bin .add 763 863,
    .bin .sub 797 863,
    .bin .mul 841 857,
    .bin .mul 47 866,
    .bin .add 767 867,
    .bin .sub 801 867,
    .bin .sub 551 554,
    .bin .add 409 870,
    .bin .sub 557 560,
    .bin .add 412 872,
    .bin .sub 563 566,
    .bin .add 415 874,
    .bin .mul 871 871,
    .bin .mul 873 873,
    .bin .add 876 877,
    .bin .mul 875 875,
    .bin .add 878 879,
    .bin .sub 880 52,
    .bin .max 881 111,
    .bin .add 52 882,
    .una .sqrt 883,
    .bin .sub 884 44,
    .una .neg 885,
    .bin .mul 54 429,
    .bin .sub 886 887,
    .bin .mul 62 888,
    .una .rcp 884,
    .bin .mul 889 890,
    .bin .mul 871 891,
    .bin .mul 47 892,
    .bin .add 860 893,
    .bin .sub 827 893,
    .bin .mul 873 891,
    .bin .mul 47 896,
    .bin .add 864 897,
    .bin .sub 831 897,
    .bin .mul 875 891,
    .bin .mul 47 900,
    .bin .add 868 901,
    .bin .sub 835 901,
    .bin .sub 552 553,
    .bin .add 444 904,
    .bin .sub 558 559,
    .bin .add 447 906,
    .bin .sub 564 565,
    .bin .add 450 908,
    .bin .mul 905 905,
    .bin .mul 907 907,
    .bin .add 910 911,
    .bin .mul 909 909,
    .bin .add 912 913,
    .bin .sub 914 52,
    .bin .max 915 111,
    .bin .add 52 916,
    .una .sqrt 917,
    .bin .sub 918 44,
    .una .neg 919,
    .bin .mul 54 464,
    .bin .sub 920 921,
    .bin .mul 60 922,
    .una .rcp 918,
    .bin .mul 923 924,
    .bin .mul 905 925,
    .bin .mul 47 926,
    .bin .add 691 927,
    .bin .sub 861 927,
    .bin .mul 907 925,
    .bin .mul 47 930,
    .bin .add 695 931,
    .bin .sub 865 931,
    .bin .mul 909 925,
    .bin .mul 47 934,
    .bin .add 699 935,
    .bin .sub 869 935,
    .bin .sub 552 554,
    .bin .add 479 938,
    .bin .sub 558 560,
    .bin .add 482 940,
    .bin .sub 564 566,
    .bin .add 485 942,
    .bin .mul 939 939,
    .bin .mul 941 941,
    .bin .add 944 945,
    .bin .mul 943 943,
    .bin .add 946 947,
    .bin .sub 948 52,
    .bin .max 949 111,
    .bin .add 52 950,
    .una .sqrt 951,
    .bin .sub 952 46,
    .una .neg 953,
    .bin .mul 56 499,
    .bin .sub 954 955,
    .bin .mul 68 956,
    .una .rcp 952,
    .bin .mul 957 958,
    .bin .mul 939 959,
    .bin .mul 47 960,
    .bin .add 928 961,
    .bin .sub 895 961,
    .bin .mul 941 959,
    .bin .mul 47 964,
    .bin .add 932 965,
    .bin .sub 899 965,
    .bin .mul 943 959,
    .bin .mul 47 968,
    .bin .add 936 969,
    .bin .sub 903 969,
    .bin .sub 553 554,
    .bin .add 514 972,
    .bin .sub 559 560,
    .bin .add 517 974,
    .bin .sub 565 566,
    .bin .add 520 976,
    .bin .mul 973 973,
    .bin .mul 975 975,
    .bin .add 978 979,
    .bin .mul 977 977,
    .bin .add 980 981,
    .bin .sub 982 52,
    .bin .max 983 111,
    .bin .add 52 984,
    .una .sqrt 985,
    .bin .sub 986 44,
    .una .neg 987,
    .bin .mul 54 534,
    .bin .sub 988 989,
    .bin .mul 60 990,
    .una .rcp 986,
    .bin .mul 991 992,
    .bin .mul 973 993,
    .bin .mul 47 994,
    .bin .add 929 995,
    .bin .sub 963 995,
    .bin .mul 975 993,
    .bin .mul 47 998,
    .bin .add 933 999,
    .bin .sub 967 999,
    .bin .mul 977 993,
    .bin .mul 47 1002,
    .bin .add 937 1003,
    .bin .sub 971 1003,
    .bin .add 549 724,
    .bin .add 550 826,
    .bin .add 551 894,
    .bin .add 552 962,
    .bin .add 553 996,
    .bin .add 554 997,
    .bin .add 555 728,
    .bin .add 556 830,
    .bin .add 557 898,
    .bin .add 558 966,
    .bin .add 559 1000,
    .bin .add 560 1001,
    .bin .add 561 732,
    .bin .add 562 834,
    .bin .add 563 902,
    .bin .add 564 970,
    .bin .add 565 1004,
    .bin .add 566 1005,
    .bin .add 0 1006,
    .bin .add 1 1007,
    .bin .add 2 1008,
    .bin .add 3 1009,
    .bin .add 4 1010,
    .bin .add 5 1011,
    .bin .add 6 1012,
    .bin .add 7 1013,
    .bin .add 8 1014,
    .bin .add 9 1015,
    .bin .add 10 1016,
    .bin .add 11 1017,
    .bin .add 12 1018,
    .bin .add 13 1019,
    .bin .add 14 1020,
    .bin .add 15 1021,
    .bin .add 16 1022,
    .bin .add 17 1023,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 1042 42,
    .una .rcp 36,
    .bin .mul 1043 1044,
    .bin .mul 1006 1045,
    .bin .mul 1007 1045,
    .bin .mul 1008 1045,
    .bin .mul 1009 1045,
    .bin .mul 1010 1045,
    .bin .mul 1011 1045,
    .bin .mul 1012 1045,
    .bin .mul 1013 1045,
    .bin .mul 1014 1045,
    .bin .mul 1015 1045,
    .bin .mul 1016 1045,
    .bin .mul 1017 1045,
    .bin .mul 1018 1045,
    .bin .mul 1019 1045,
    .bin .mul 1020 1045,
    .bin .mul 1021 1045,
    .bin .mul 1022 1045,
    .bin .mul 1023 1045,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0x4030000000000000 (16) 1],
  [1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 114, 117, 581, 586], [⟨.ge, 0, 1064⟩, ⟨.le, 0, 1065⟩, ⟨.ge, 1, 1064⟩, ⟨.le, 1, 1065⟩, ⟨.ge, 2, 1064⟩, ⟨.le, 2, 1065⟩, ⟨.ge, 3, 1064⟩, ⟨.le, 3, 1065⟩, ⟨.ge, 4, 1064⟩, ⟨.le, 4, 1065⟩, ⟨.ge, 5, 1064⟩, ⟨.le, 5, 1065⟩, ⟨.ge, 6, 1064⟩, ⟨.le, 6, 1065⟩, ⟨.ge, 7, 1064⟩, ⟨.le, 7, 1065⟩, ⟨.ge, 8, 1064⟩, ⟨.le, 8, 1065⟩, ⟨.ge, 9, 1064⟩, ⟨.le, 9, 1065⟩, ⟨.ge, 10, 1064⟩, ⟨.le, 10, 1065⟩, ⟨.ge, 11, 1064⟩, ⟨.le, 11, 1065⟩, ⟨.ge, 12, 1064⟩, ⟨.le, 12, 1065⟩, ⟨.ge, 13, 1064⟩, ⟨.le, 13, 1065⟩, ⟨.ge, 14, 1064⟩, ⟨.le, 14, 1065⟩, ⟨.ge, 15, 1064⟩, ⟨.le, 15, 1065⟩, ⟨.ge, 16, 1064⟩, ⟨.le, 16, 1065⟩, ⟨.ge, 17, 1064⟩, ⟨.le, 17, 1065⟩, ⟨.ge, 18, 1066⟩, ⟨.le, 18, 47⟩, ⟨.ge, 19, 1066⟩, ⟨.le, 19, 47⟩, ⟨.ge, 20, 1066⟩, ⟨.le, 20, 47⟩, ⟨.ge, 21, 1066⟩, ⟨.le, 21, 47⟩, ⟨.ge, 22, 1066⟩, ⟨.le, 22, 47⟩, ⟨.ge, 23, 1066⟩, ⟨.le, 23, 47⟩, ⟨.ge, 24, 1066⟩, ⟨.le, 24, 47⟩, ⟨.ge, 25, 1066⟩, ⟨.le, 25, 47⟩, ⟨.ge, 26, 1066⟩, ⟨.le, 26, 47⟩, ⟨.ge, 27, 1066⟩, ⟨.le, 27, 47⟩, ⟨.ge, 28, 1066⟩, ⟨.le, 28, 47⟩, ⟨.ge, 29, 1066⟩, ⟨.le, 29, 47⟩, ⟨.ge, 30, 1066⟩, ⟨.le, 30, 47⟩, ⟨.ge, 31, 1066⟩, ⟨.le, 31, 47⟩, ⟨.ge, 32, 1066⟩, ⟨.le, 32, 47⟩, ⟨.ge, 33, 1066⟩, ⟨.le, 33, 47⟩, ⟨.ge, 34, 1066⟩, ⟨.le, 34, 47⟩, ⟨.ge, 35, 1066⟩, ⟨.le, 35, 47⟩, ⟨.ge, 36, 1067⟩, ⟨.le, 36, 1068⟩, ⟨.ge, 37, 111⟩, ⟨.le, 37, 1067⟩, ⟨.ge, 38, 111⟩, ⟨.le, 38, 1067⟩, ⟨.ge, 39, 111⟩, ⟨.le, 39, 1067⟩, ⟨.ge, 40, 1069⟩, ⟨.le, 40, 1070⟩, ⟨.ge, 41, 111⟩, ⟨.le, 41, 1071⟩, ⟨.ge, 42, 111⟩, ⟨.le, 42, 1069⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 657, 369, 370, 371, 658, 372, 373, 374, 659, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 660, 436, 437, 438, 661, 439, 440, 441, 662, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 663, 503, 504, 505, 664, 506, 507, 508, 665, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 666, 535, 536, 537, 667, 538, 539, 540, 668, 541, 542, 543, 544, 545, 669, 546, 547, 548, 549, 550, 670, 551, 552, 553, 554, 555, 671, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 672, 920, 921, 933, 983, 984, 996, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 829, 922, 923, 924, 958, 985, 986, 987, 1021, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 883, 925, 926, 927, 968, 988, 989, 990, 1031, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 830, 934, 935, 936, 959, 997, 998, 999, 1022, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 775, 928, 929, 930, 948, 991, 992, 993, 1011, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 776, 937, 938, 939, 949, 1000, 1001, 1002, 1012, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 884, 940, 941, 942, 969, 1003, 1004, 1005, 1032, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 914, 943, 944, 945, 977, 1006, 1007, 1008, 1040, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 885, 950, 951, 952, 970, 1013, 1014, 1015, 1033, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 915, 953, 954, 955, 978, 1016, 1017, 1018, 1041, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 886, 960, 961, 962, 971, 1023, 1024, 1025, 1034, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 916, 963, 964, 965, 979, 1026, 1027, 1028, 1042, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 917, 972, 973, 974, 980, 1035, 1036, 1037, 1043, 655, 773, 827, 881, 912, 918, 931, 946, 956, 966, 975, 981, 994, 1009, 1019, 1029, 1038, 1044, 656, 774, 828, 882, 913, 919, 932, 947, 957, 967, 976, 982, 995, 1010, 1020, 1030, 1039, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
