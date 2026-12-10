import DensityFourOneRupCore
namespace TruncatedSquare.Proof.DensityFourOneRup.Mask0
open TruncatedSquare.Proof.DensityFourOneRup
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def required : List (List (Nat × Bool)) := [
  [(226, true), (273, true), (274, true), (276, true), (277, true), (278, true), (279, true), (280, true), (282, true), (283, true), (284, true), (325, true), (329, true), (330, true), (331, true), (332, true), (335, true)], -- original index 193
  [(278, true), (325, true), (326, true), (328, true), (329, true), (330, true), (331, true), (332, true), (334, true), (335, true), (336, true), (377, true), (381, true), (382, true), (383, true), (384, true), (387, true)], -- original index 237
  [(274, true), (277, true), (278, true), (279, true), (325, true), (326, true), (327, true), (328, true), (329, true), (330, true), (331, true), (332, true), (335, true), (380, true), (381, true), (383, true), (384, true)], -- original index 238
  [(273, true), (277, true), (278, true), (279, true), (280, true), (283, true), (325, true), (326, true), (328, true), (329, true), (330, true), (331, true), (332, true), (334, true), (335, true), (336, true), (384, true)], -- original index 239
  [(325, true), (329, true), (330, true), (331, true), (332, true), (335, true), (377, true), (378, true), (380, true), (381, true), (382, true), (383, true), (384, true), (386, true), (387, true), (388, true), (436, true)], -- original index 283
  [(333, true)], -- original index 484
  [(277, false)], -- original index 485
  [(281, false)], -- original index 486
  [(285, false)], -- original index 487
  [(325, false)], -- original index 488
  [(329, false)], -- original index 489
  [(337, false)], -- original index 490
  [(381, false)], -- original index 491
  [(385, false)], -- original index 492
  [(389, false)], -- original index 493
  [(437, false)], -- original index 494
  [(222, false), (274, false)], -- original index 497
  [(222, false), (327, false)], -- original index 503
  [(222, false), (328, false)], -- original index 504
  [(223, false), (274, false)], -- original index 507
  [(223, false), (327, false)], -- original index 513
  [(223, false), (328, false)], -- original index 514
  [(226, false), (274, false)], -- original index 516
  [(226, false), (327, false)], -- original index 522
  [(226, false), (328, false)], -- original index 523
  [(274, false), (275, false)], -- original index 525
  [(274, false), (276, false)], -- original index 526
  [(274, false), (280, false)], -- original index 529
  [(274, false), (327, false)], -- original index 530
  [(274, false), (328, false)], -- original index 531
  [(275, false), (327, false)], -- original index 537
  [(275, false), (328, false)], -- original index 538
  [(276, false), (327, false)], -- original index 543
  [(276, false), (328, false)], -- original index 544
  [(278, false), (327, false)], -- original index 548
  [(278, false), (328, false)], -- original index 549
  [(279, false), (327, false)], -- original index 552
  [(279, false), (328, false)], -- original index 553
  [(280, false), (327, false)], -- original index 555
  [(280, false), (328, false)], -- original index 556
  [(327, false), (328, false)], -- original index 558
  [(327, false), (332, false)], -- original index 559
  [(328, false), (332, false)], -- original index 560
  [(221, false), (274, false)], -- original index 564
  [(221, false), (327, false)], -- original index 570
  [(221, false), (328, false)], -- original index 571
  [(269, false), (274, false)], -- original index 576
  [(269, false), (327, false)], -- original index 582
  [(269, false), (328, false)], -- original index 583
  [(273, false), (274, false)], -- original index 588
  [(273, false), (327, false)], -- original index 594
  [(273, false), (328, false)], -- original index 595
  [(333, false), (230, false)], -- original index 735
  [(333, false), (231, false)], -- original index 736
  [(333, false), (234, false)], -- original index 737
  [(333, false), (282, false)], -- original index 738
  [(333, false), (283, false)], -- original index 739
  [(333, false), (284, false)], -- original index 740
  [(333, false), (286, false)], -- original index 741
  [(333, false), (287, false)], -- original index 742
  [(333, false), (288, false)], -- original index 743
  [(333, false), (335, false)], -- original index 744
  [(333, false), (336, false)], -- original index 745
  [(333, false), (340, false)], -- original index 746
  [(333, false), (278, false)], -- original index 849
  [(333, false), (279, false)], -- original index 850
  [(333, false), (330, false)], -- original index 852
  [(333, false), (331, false)], -- original index 853
  [(333, false), (332, false)], -- original index 854
  [(333, false), (334, false)], -- original index 855
  [(333, false), (383, false)], -- original index 858
  [(333, false), (384, false)], -- original index 859
  [(333, false), (388, false)], -- original index 860
  [(326, false), (327, false)], -- original index 873
  [(326, false), (378, false)], -- original index 875
  [(326, false), (379, false)], -- original index 876
  [(326, false), (380, false)], -- original index 877
  [(326, false), (382, false)], -- original index 878
  [(326, false), (431, false)], -- original index 881
  [(326, false), (432, false)], -- original index 882
  [(326, false), (436, false)], -- original index 883
  [(327, false), (378, false)], -- original index 885
  [(327, false), (379, false)], -- original index 886
  [(327, false), (380, false)], -- original index 887
  [(327, false), (382, false)], -- original index 888
  [(327, false), (431, false)], -- original index 891
  [(327, false), (432, false)], -- original index 892
  [(327, false), (436, false)], -- original index 893
  [(378, false), (380, false)], -- original index 904
  [(379, false), (380, false)], -- original index 911
  [(380, false), (382, false)], -- original index 918
  [(380, false), (431, false)], -- original index 921
  [(380, false), (432, false)], -- original index 922
  [(380, false), (436, false)], -- original index 923
  [(373, false), (326, false)], -- original index 951
  [(373, false), (327, false)], -- original index 952
  [(373, false), (380, false)], -- original index 956
  [(377, false), (326, false)], -- original index 963
  [(377, false), (327, false)], -- original index 964
  [(377, false), (380, false)], -- original index 968
  [(429, false), (326, false)], -- original index 987
  [(429, false), (327, false)], -- original index 988
  [(429, false), (380, false)], -- original index 992
  [(333, false), (338, false)], -- original index 1067
  [(333, false), (386, false)], -- original index 1068
  [(333, false), (387, false)], -- original index 1069
  [(333, false), (390, false)], -- original index 1071
  [(333, false), (391, false)], -- original index 1072
  [(333, false), (392, false)], -- original index 1073
  [(333, false), (439, false)], -- original index 1074
  [(333, false), (440, false)], -- original index 1075
  [(333, false), (444, false)] -- original index 1076
]
theorem contradiction (a : Nat → Bool) (h : ∀ c ∈ required, clause a c) : False := by
  have c193 : a 226 = true ∨ a 273 = true ∨ a 274 = true ∨ a 276 = true ∨ a 277 = true ∨ a 278 = true ∨ a 279 = true ∨ a 280 = true ∨ a 282 = true ∨ a 283 = true ∨ a 284 = true ∨ a 325 = true ∨ a 329 = true ∨ a 330 = true ∨ a 331 = true ∨ a 332 = true ∨ a 335 = true ∨ False := h [(226, true), (273, true), (274, true), (276, true), (277, true), (278, true), (279, true), (280, true), (282, true), (283, true), (284, true), (325, true), (329, true), (330, true), (331, true), (332, true), (335, true)] (by decide +kernel)
  have c237 : a 278 = true ∨ a 325 = true ∨ a 326 = true ∨ a 328 = true ∨ a 329 = true ∨ a 330 = true ∨ a 331 = true ∨ a 332 = true ∨ a 334 = true ∨ a 335 = true ∨ a 336 = true ∨ a 377 = true ∨ a 381 = true ∨ a 382 = true ∨ a 383 = true ∨ a 384 = true ∨ a 387 = true ∨ False := h [(278, true), (325, true), (326, true), (328, true), (329, true), (330, true), (331, true), (332, true), (334, true), (335, true), (336, true), (377, true), (381, true), (382, true), (383, true), (384, true), (387, true)] (by decide +kernel)
  have c238 : a 274 = true ∨ a 277 = true ∨ a 278 = true ∨ a 279 = true ∨ a 325 = true ∨ a 326 = true ∨ a 327 = true ∨ a 328 = true ∨ a 329 = true ∨ a 330 = true ∨ a 331 = true ∨ a 332 = true ∨ a 335 = true ∨ a 380 = true ∨ a 381 = true ∨ a 383 = true ∨ a 384 = true ∨ False := h [(274, true), (277, true), (278, true), (279, true), (325, true), (326, true), (327, true), (328, true), (329, true), (330, true), (331, true), (332, true), (335, true), (380, true), (381, true), (383, true), (384, true)] (by decide +kernel)
  have c239 : a 273 = true ∨ a 277 = true ∨ a 278 = true ∨ a 279 = true ∨ a 280 = true ∨ a 283 = true ∨ a 325 = true ∨ a 326 = true ∨ a 328 = true ∨ a 329 = true ∨ a 330 = true ∨ a 331 = true ∨ a 332 = true ∨ a 334 = true ∨ a 335 = true ∨ a 336 = true ∨ a 384 = true ∨ False := h [(273, true), (277, true), (278, true), (279, true), (280, true), (283, true), (325, true), (326, true), (328, true), (329, true), (330, true), (331, true), (332, true), (334, true), (335, true), (336, true), (384, true)] (by decide +kernel)
  have c283 : a 325 = true ∨ a 329 = true ∨ a 330 = true ∨ a 331 = true ∨ a 332 = true ∨ a 335 = true ∨ a 377 = true ∨ a 378 = true ∨ a 380 = true ∨ a 381 = true ∨ a 382 = true ∨ a 383 = true ∨ a 384 = true ∨ a 386 = true ∨ a 387 = true ∨ a 388 = true ∨ a 436 = true ∨ False := h [(325, true), (329, true), (330, true), (331, true), (332, true), (335, true), (377, true), (378, true), (380, true), (381, true), (382, true), (383, true), (384, true), (386, true), (387, true), (388, true), (436, true)] (by decide +kernel)
  have c484 : a 333 = true ∨ False := h [(333, true)] (by decide +kernel)
  have c485 : a 277 = false ∨ False := h [(277, false)] (by decide +kernel)
  have c486 : a 281 = false ∨ False := h [(281, false)] (by decide +kernel)
  have c487 : a 285 = false ∨ False := h [(285, false)] (by decide +kernel)
  have c488 : a 325 = false ∨ False := h [(325, false)] (by decide +kernel)
  have c489 : a 329 = false ∨ False := h [(329, false)] (by decide +kernel)
  have c490 : a 337 = false ∨ False := h [(337, false)] (by decide +kernel)
  have c491 : a 381 = false ∨ False := h [(381, false)] (by decide +kernel)
  have c492 : a 385 = false ∨ False := h [(385, false)] (by decide +kernel)
  have c493 : a 389 = false ∨ False := h [(389, false)] (by decide +kernel)
  have c494 : a 437 = false ∨ False := h [(437, false)] (by decide +kernel)
  have c497 : a 222 = false ∨ a 274 = false ∨ False := h [(222, false), (274, false)] (by decide +kernel)
  have c503 : a 222 = false ∨ a 327 = false ∨ False := h [(222, false), (327, false)] (by decide +kernel)
  have c504 : a 222 = false ∨ a 328 = false ∨ False := h [(222, false), (328, false)] (by decide +kernel)
  have c507 : a 223 = false ∨ a 274 = false ∨ False := h [(223, false), (274, false)] (by decide +kernel)
  have c513 : a 223 = false ∨ a 327 = false ∨ False := h [(223, false), (327, false)] (by decide +kernel)
  have c514 : a 223 = false ∨ a 328 = false ∨ False := h [(223, false), (328, false)] (by decide +kernel)
  have c516 : a 226 = false ∨ a 274 = false ∨ False := h [(226, false), (274, false)] (by decide +kernel)
  have c522 : a 226 = false ∨ a 327 = false ∨ False := h [(226, false), (327, false)] (by decide +kernel)
  have c523 : a 226 = false ∨ a 328 = false ∨ False := h [(226, false), (328, false)] (by decide +kernel)
  have c525 : a 274 = false ∨ a 275 = false ∨ False := h [(274, false), (275, false)] (by decide +kernel)
  have c526 : a 274 = false ∨ a 276 = false ∨ False := h [(274, false), (276, false)] (by decide +kernel)
  have c529 : a 274 = false ∨ a 280 = false ∨ False := h [(274, false), (280, false)] (by decide +kernel)
  have c530 : a 274 = false ∨ a 327 = false ∨ False := h [(274, false), (327, false)] (by decide +kernel)
  have c531 : a 274 = false ∨ a 328 = false ∨ False := h [(274, false), (328, false)] (by decide +kernel)
  have c537 : a 275 = false ∨ a 327 = false ∨ False := h [(275, false), (327, false)] (by decide +kernel)
  have c538 : a 275 = false ∨ a 328 = false ∨ False := h [(275, false), (328, false)] (by decide +kernel)
  have c543 : a 276 = false ∨ a 327 = false ∨ False := h [(276, false), (327, false)] (by decide +kernel)
  have c544 : a 276 = false ∨ a 328 = false ∨ False := h [(276, false), (328, false)] (by decide +kernel)
  have c548 : a 278 = false ∨ a 327 = false ∨ False := h [(278, false), (327, false)] (by decide +kernel)
  have c549 : a 278 = false ∨ a 328 = false ∨ False := h [(278, false), (328, false)] (by decide +kernel)
  have c552 : a 279 = false ∨ a 327 = false ∨ False := h [(279, false), (327, false)] (by decide +kernel)
  have c553 : a 279 = false ∨ a 328 = false ∨ False := h [(279, false), (328, false)] (by decide +kernel)
  have c555 : a 280 = false ∨ a 327 = false ∨ False := h [(280, false), (327, false)] (by decide +kernel)
  have c556 : a 280 = false ∨ a 328 = false ∨ False := h [(280, false), (328, false)] (by decide +kernel)
  have c558 : a 327 = false ∨ a 328 = false ∨ False := h [(327, false), (328, false)] (by decide +kernel)
  have c559 : a 327 = false ∨ a 332 = false ∨ False := h [(327, false), (332, false)] (by decide +kernel)
  have c560 : a 328 = false ∨ a 332 = false ∨ False := h [(328, false), (332, false)] (by decide +kernel)
  have c564 : a 221 = false ∨ a 274 = false ∨ False := h [(221, false), (274, false)] (by decide +kernel)
  have c570 : a 221 = false ∨ a 327 = false ∨ False := h [(221, false), (327, false)] (by decide +kernel)
  have c571 : a 221 = false ∨ a 328 = false ∨ False := h [(221, false), (328, false)] (by decide +kernel)
  have c576 : a 269 = false ∨ a 274 = false ∨ False := h [(269, false), (274, false)] (by decide +kernel)
  have c582 : a 269 = false ∨ a 327 = false ∨ False := h [(269, false), (327, false)] (by decide +kernel)
  have c583 : a 269 = false ∨ a 328 = false ∨ False := h [(269, false), (328, false)] (by decide +kernel)
  have c588 : a 273 = false ∨ a 274 = false ∨ False := h [(273, false), (274, false)] (by decide +kernel)
  have c594 : a 273 = false ∨ a 327 = false ∨ False := h [(273, false), (327, false)] (by decide +kernel)
  have c595 : a 273 = false ∨ a 328 = false ∨ False := h [(273, false), (328, false)] (by decide +kernel)
  have c735 : a 333 = false ∨ a 230 = false ∨ False := h [(333, false), (230, false)] (by decide +kernel)
  have c736 : a 333 = false ∨ a 231 = false ∨ False := h [(333, false), (231, false)] (by decide +kernel)
  have c737 : a 333 = false ∨ a 234 = false ∨ False := h [(333, false), (234, false)] (by decide +kernel)
  have c738 : a 333 = false ∨ a 282 = false ∨ False := h [(333, false), (282, false)] (by decide +kernel)
  have c739 : a 333 = false ∨ a 283 = false ∨ False := h [(333, false), (283, false)] (by decide +kernel)
  have c740 : a 333 = false ∨ a 284 = false ∨ False := h [(333, false), (284, false)] (by decide +kernel)
  have c741 : a 333 = false ∨ a 286 = false ∨ False := h [(333, false), (286, false)] (by decide +kernel)
  have c742 : a 333 = false ∨ a 287 = false ∨ False := h [(333, false), (287, false)] (by decide +kernel)
  have c743 : a 333 = false ∨ a 288 = false ∨ False := h [(333, false), (288, false)] (by decide +kernel)
  have c744 : a 333 = false ∨ a 335 = false ∨ False := h [(333, false), (335, false)] (by decide +kernel)
  have c745 : a 333 = false ∨ a 336 = false ∨ False := h [(333, false), (336, false)] (by decide +kernel)
  have c746 : a 333 = false ∨ a 340 = false ∨ False := h [(333, false), (340, false)] (by decide +kernel)
  have c849 : a 333 = false ∨ a 278 = false ∨ False := h [(333, false), (278, false)] (by decide +kernel)
  have c850 : a 333 = false ∨ a 279 = false ∨ False := h [(333, false), (279, false)] (by decide +kernel)
  have c852 : a 333 = false ∨ a 330 = false ∨ False := h [(333, false), (330, false)] (by decide +kernel)
  have c853 : a 333 = false ∨ a 331 = false ∨ False := h [(333, false), (331, false)] (by decide +kernel)
  have c854 : a 333 = false ∨ a 332 = false ∨ False := h [(333, false), (332, false)] (by decide +kernel)
  have c855 : a 333 = false ∨ a 334 = false ∨ False := h [(333, false), (334, false)] (by decide +kernel)
  have c858 : a 333 = false ∨ a 383 = false ∨ False := h [(333, false), (383, false)] (by decide +kernel)
  have c859 : a 333 = false ∨ a 384 = false ∨ False := h [(333, false), (384, false)] (by decide +kernel)
  have c860 : a 333 = false ∨ a 388 = false ∨ False := h [(333, false), (388, false)] (by decide +kernel)
  have c873 : a 326 = false ∨ a 327 = false ∨ False := h [(326, false), (327, false)] (by decide +kernel)
  have c875 : a 326 = false ∨ a 378 = false ∨ False := h [(326, false), (378, false)] (by decide +kernel)
  have c876 : a 326 = false ∨ a 379 = false ∨ False := h [(326, false), (379, false)] (by decide +kernel)
  have c877 : a 326 = false ∨ a 380 = false ∨ False := h [(326, false), (380, false)] (by decide +kernel)
  have c878 : a 326 = false ∨ a 382 = false ∨ False := h [(326, false), (382, false)] (by decide +kernel)
  have c881 : a 326 = false ∨ a 431 = false ∨ False := h [(326, false), (431, false)] (by decide +kernel)
  have c882 : a 326 = false ∨ a 432 = false ∨ False := h [(326, false), (432, false)] (by decide +kernel)
  have c883 : a 326 = false ∨ a 436 = false ∨ False := h [(326, false), (436, false)] (by decide +kernel)
  have c885 : a 327 = false ∨ a 378 = false ∨ False := h [(327, false), (378, false)] (by decide +kernel)
  have c886 : a 327 = false ∨ a 379 = false ∨ False := h [(327, false), (379, false)] (by decide +kernel)
  have c887 : a 327 = false ∨ a 380 = false ∨ False := h [(327, false), (380, false)] (by decide +kernel)
  have c888 : a 327 = false ∨ a 382 = false ∨ False := h [(327, false), (382, false)] (by decide +kernel)
  have c891 : a 327 = false ∨ a 431 = false ∨ False := h [(327, false), (431, false)] (by decide +kernel)
  have c892 : a 327 = false ∨ a 432 = false ∨ False := h [(327, false), (432, false)] (by decide +kernel)
  have c893 : a 327 = false ∨ a 436 = false ∨ False := h [(327, false), (436, false)] (by decide +kernel)
  have c904 : a 378 = false ∨ a 380 = false ∨ False := h [(378, false), (380, false)] (by decide +kernel)
  have c911 : a 379 = false ∨ a 380 = false ∨ False := h [(379, false), (380, false)] (by decide +kernel)
  have c918 : a 380 = false ∨ a 382 = false ∨ False := h [(380, false), (382, false)] (by decide +kernel)
  have c921 : a 380 = false ∨ a 431 = false ∨ False := h [(380, false), (431, false)] (by decide +kernel)
  have c922 : a 380 = false ∨ a 432 = false ∨ False := h [(380, false), (432, false)] (by decide +kernel)
  have c923 : a 380 = false ∨ a 436 = false ∨ False := h [(380, false), (436, false)] (by decide +kernel)
  have c951 : a 373 = false ∨ a 326 = false ∨ False := h [(373, false), (326, false)] (by decide +kernel)
  have c952 : a 373 = false ∨ a 327 = false ∨ False := h [(373, false), (327, false)] (by decide +kernel)
  have c956 : a 373 = false ∨ a 380 = false ∨ False := h [(373, false), (380, false)] (by decide +kernel)
  have c963 : a 377 = false ∨ a 326 = false ∨ False := h [(377, false), (326, false)] (by decide +kernel)
  have c964 : a 377 = false ∨ a 327 = false ∨ False := h [(377, false), (327, false)] (by decide +kernel)
  have c968 : a 377 = false ∨ a 380 = false ∨ False := h [(377, false), (380, false)] (by decide +kernel)
  have c987 : a 429 = false ∨ a 326 = false ∨ False := h [(429, false), (326, false)] (by decide +kernel)
  have c988 : a 429 = false ∨ a 327 = false ∨ False := h [(429, false), (327, false)] (by decide +kernel)
  have c992 : a 429 = false ∨ a 380 = false ∨ False := h [(429, false), (380, false)] (by decide +kernel)
  have c1067 : a 333 = false ∨ a 338 = false ∨ False := h [(333, false), (338, false)] (by decide +kernel)
  have c1068 : a 333 = false ∨ a 386 = false ∨ False := h [(333, false), (386, false)] (by decide +kernel)
  have c1069 : a 333 = false ∨ a 387 = false ∨ False := h [(333, false), (387, false)] (by decide +kernel)
  have c1071 : a 333 = false ∨ a 390 = false ∨ False := h [(333, false), (390, false)] (by decide +kernel)
  have c1072 : a 333 = false ∨ a 391 = false ∨ False := h [(333, false), (391, false)] (by decide +kernel)
  have c1073 : a 333 = false ∨ a 392 = false ∨ False := h [(333, false), (392, false)] (by decide +kernel)
  have c1074 : a 333 = false ∨ a 439 = false ∨ False := h [(333, false), (439, false)] (by decide +kernel)
  have c1075 : a 333 = false ∨ a 440 = false ∨ False := h [(333, false), (440, false)] (by decide +kernel)
  have c1076 : a 333 = false ∨ a 444 = false ∨ False := h [(333, false), (444, false)] (by decide +kernel)
  have c1125 : a 328 = true ∨ a 326 = true ∨ a 327 = true ∨ a 380 = true ∨ False := by
    by_contra hn
    have u328n : a 328 = false := by
      have hx : ¬ (a 328 = true) := fun hh => hn (Or.inl hh)
      cases he : a 328 <;> simp [he] at hx ⊢
    have u326n : a 326 = false := by
      have hx : ¬ (a 326 = true) := fun hh => hn (Or.inr (Or.inl hh))
      cases he : a 326 <;> simp [he] at hx ⊢
    have u327n : a 327 = false := by
      have hx : ¬ (a 327 = true) := fun hh => hn (Or.inr (Or.inr (Or.inl hh)))
      cases he : a 327 <;> simp [he] at hx ⊢
    have u380n : a 380 = false := by
      have hx : ¬ (a 380 = true) := fun hh => hn (Or.inr (Or.inr (Or.inr (Or.inl hh))))
      cases he : a 380 <;> simp [he] at hx ⊢
    have u333p : a 333 = true := by simpa using c484
    have u277n : a 277 = false := by simpa using c485
    have u281n : a 281 = false := by simpa using c486
    have u285n : a 285 = false := by simpa using c487
    have u325n : a 325 = false := by simpa using c488
    have u329n : a 329 = false := by simpa using c489
    have u337n : a 337 = false := by simpa using c490
    have u381n : a 381 = false := by simpa using c491
    have u385n : a 385 = false := by simpa using c492
    have u389n : a 389 = false := by simpa using c493
    have u437n : a 437 = false := by simpa using c494
    have u230n : a 230 = false := by simpa [u333p] using c735
    have u231n : a 231 = false := by simpa [u333p] using c736
    have u234n : a 234 = false := by simpa [u333p] using c737
    have u282n : a 282 = false := by simpa [u333p] using c738
    have u283n : a 283 = false := by simpa [u333p] using c739
    have u284n : a 284 = false := by simpa [u333p] using c740
    have u286n : a 286 = false := by simpa [u333p] using c741
    have u287n : a 287 = false := by simpa [u333p] using c742
    have u288n : a 288 = false := by simpa [u333p] using c743
    have u335n : a 335 = false := by simpa [u333p] using c744
    have u336n : a 336 = false := by simpa [u333p] using c745
    have u340n : a 340 = false := by simpa [u333p] using c746
    have u278n : a 278 = false := by simpa [u333p] using c849
    have u279n : a 279 = false := by simpa [u333p] using c850
    have u330n : a 330 = false := by simpa [u333p] using c852
    have u331n : a 331 = false := by simpa [u333p] using c853
    have u332n : a 332 = false := by simpa [u333p] using c854
    have u334n : a 334 = false := by simpa [u333p] using c855
    have u383n : a 383 = false := by simpa [u333p] using c858
    have u384n : a 384 = false := by simpa [u333p] using c859
    have u388n : a 388 = false := by simpa [u333p] using c860
    have u338n : a 338 = false := by simpa [u333p] using c1067
    have u386n : a 386 = false := by simpa [u333p] using c1068
    have u387n : a 387 = false := by simpa [u333p] using c1069
    have u390n : a 390 = false := by simpa [u333p] using c1071
    have u391n : a 391 = false := by simpa [u333p] using c1072
    have u392n : a 392 = false := by simpa [u333p] using c1073
    have u439n : a 439 = false := by simpa [u333p] using c1074
    have u440n : a 440 = false := by simpa [u333p] using c1075
    have u444n : a 444 = false := by simpa [u333p] using c1076
    have u274p : a 274 = true := by simpa [u277n, u278n, u279n, u325n, u326n, u327n, u328n, u329n, u330n, u331n, u332n, u335n, u380n, u381n, u383n, u384n] using c238
    have u222n : a 222 = false := by simpa [u274p] using c497
    have u223n : a 223 = false := by simpa [u274p] using c507
    have u226n : a 226 = false := by simpa [u274p] using c516
    have u275n : a 275 = false := by simpa [u274p] using c525
    have u276n : a 276 = false := by simpa [u274p] using c526
    have u280n : a 280 = false := by simpa [u274p] using c529
    have u221n : a 221 = false := by simpa [u274p] using c564
    have u269n : a 269 = false := by simpa [u274p] using c576
    have u273n : a 273 = false := by simpa [u274p] using c588
    have hf : False := by simpa [u273n, u277n, u278n, u279n, u280n, u283n, u325n, u326n, u328n, u329n, u330n, u331n, u332n, u334n, u335n, u336n, u384n] using c239
    exact hf
  have c1126 : a 328 = false ∨ False := by
    by_contra hn
    have u328p : a 328 = true := by
      have hx : ¬ (a 328 = false) := fun hh => hn (Or.inl hh)
      cases he : a 328 <;> simp [he] at hx ⊢
    have u333p : a 333 = true := by simpa using c484
    have u277n : a 277 = false := by simpa using c485
    have u281n : a 281 = false := by simpa using c486
    have u285n : a 285 = false := by simpa using c487
    have u325n : a 325 = false := by simpa using c488
    have u329n : a 329 = false := by simpa using c489
    have u337n : a 337 = false := by simpa using c490
    have u381n : a 381 = false := by simpa using c491
    have u385n : a 385 = false := by simpa using c492
    have u389n : a 389 = false := by simpa using c493
    have u437n : a 437 = false := by simpa using c494
    have u222n : a 222 = false := by simpa [u328p] using c504
    have u223n : a 223 = false := by simpa [u328p] using c514
    have u226n : a 226 = false := by simpa [u328p] using c523
    have u274n : a 274 = false := by simpa [u328p] using c531
    have u275n : a 275 = false := by simpa [u328p] using c538
    have u276n : a 276 = false := by simpa [u328p] using c544
    have u278n : a 278 = false := by simpa [u328p] using c549
    have u279n : a 279 = false := by simpa [u328p] using c553
    have u280n : a 280 = false := by simpa [u328p] using c556
    have u327n : a 327 = false := by simpa [u328p] using c558
    have u332n : a 332 = false := by simpa [u328p] using c560
    have u221n : a 221 = false := by simpa [u328p] using c571
    have u269n : a 269 = false := by simpa [u328p] using c583
    have u273n : a 273 = false := by simpa [u328p] using c595
    have u230n : a 230 = false := by simpa [u333p] using c735
    have u231n : a 231 = false := by simpa [u333p] using c736
    have u234n : a 234 = false := by simpa [u333p] using c737
    have u282n : a 282 = false := by simpa [u333p] using c738
    have u283n : a 283 = false := by simpa [u333p] using c739
    have u284n : a 284 = false := by simpa [u333p] using c740
    have u286n : a 286 = false := by simpa [u333p] using c741
    have u287n : a 287 = false := by simpa [u333p] using c742
    have u288n : a 288 = false := by simpa [u333p] using c743
    have u335n : a 335 = false := by simpa [u333p] using c744
    have u336n : a 336 = false := by simpa [u333p] using c745
    have u340n : a 340 = false := by simpa [u333p] using c746
    have u330n : a 330 = false := by simpa [u333p] using c852
    have u331n : a 331 = false := by simpa [u333p] using c853
    have u334n : a 334 = false := by simpa [u333p] using c855
    have u383n : a 383 = false := by simpa [u333p] using c858
    have u384n : a 384 = false := by simpa [u333p] using c859
    have u388n : a 388 = false := by simpa [u333p] using c860
    have u338n : a 338 = false := by simpa [u333p] using c1067
    have u386n : a 386 = false := by simpa [u333p] using c1068
    have u387n : a 387 = false := by simpa [u333p] using c1069
    have u390n : a 390 = false := by simpa [u333p] using c1071
    have u391n : a 391 = false := by simpa [u333p] using c1072
    have u392n : a 392 = false := by simpa [u333p] using c1073
    have u439n : a 439 = false := by simpa [u333p] using c1074
    have u440n : a 440 = false := by simpa [u333p] using c1075
    have u444n : a 444 = false := by simpa [u333p] using c1076
    have hf : False := by simpa [u226n, u273n, u274n, u276n, u277n, u278n, u279n, u280n, u282n, u283n, u284n, u325n, u329n, u330n, u331n, u332n, u335n] using c193
    exact hf
  have c1127 : a 326 = false ∨ False := by
    by_contra hn
    have u326p : a 326 = true := by
      have hx : ¬ (a 326 = false) := fun hh => hn (Or.inl hh)
      cases he : a 326 <;> simp [he] at hx ⊢
    have u333p : a 333 = true := by simpa using c484
    have u277n : a 277 = false := by simpa using c485
    have u281n : a 281 = false := by simpa using c486
    have u285n : a 285 = false := by simpa using c487
    have u325n : a 325 = false := by simpa using c488
    have u329n : a 329 = false := by simpa using c489
    have u337n : a 337 = false := by simpa using c490
    have u381n : a 381 = false := by simpa using c491
    have u385n : a 385 = false := by simpa using c492
    have u389n : a 389 = false := by simpa using c493
    have u437n : a 437 = false := by simpa using c494
    have u230n : a 230 = false := by simpa [u333p] using c735
    have u231n : a 231 = false := by simpa [u333p] using c736
    have u234n : a 234 = false := by simpa [u333p] using c737
    have u282n : a 282 = false := by simpa [u333p] using c738
    have u283n : a 283 = false := by simpa [u333p] using c739
    have u284n : a 284 = false := by simpa [u333p] using c740
    have u286n : a 286 = false := by simpa [u333p] using c741
    have u287n : a 287 = false := by simpa [u333p] using c742
    have u288n : a 288 = false := by simpa [u333p] using c743
    have u335n : a 335 = false := by simpa [u333p] using c744
    have u336n : a 336 = false := by simpa [u333p] using c745
    have u340n : a 340 = false := by simpa [u333p] using c746
    have u278n : a 278 = false := by simpa [u333p] using c849
    have u279n : a 279 = false := by simpa [u333p] using c850
    have u330n : a 330 = false := by simpa [u333p] using c852
    have u331n : a 331 = false := by simpa [u333p] using c853
    have u332n : a 332 = false := by simpa [u333p] using c854
    have u334n : a 334 = false := by simpa [u333p] using c855
    have u383n : a 383 = false := by simpa [u333p] using c858
    have u384n : a 384 = false := by simpa [u333p] using c859
    have u388n : a 388 = false := by simpa [u333p] using c860
    have u327n : a 327 = false := by simpa [u326p] using c873
    have u378n : a 378 = false := by simpa [u326p] using c875
    have u379n : a 379 = false := by simpa [u326p] using c876
    have u380n : a 380 = false := by simpa [u326p] using c877
    have u382n : a 382 = false := by simpa [u326p] using c878
    have u431n : a 431 = false := by simpa [u326p] using c881
    have u432n : a 432 = false := by simpa [u326p] using c882
    have u436n : a 436 = false := by simpa [u326p] using c883
    have u373n : a 373 = false := by simpa [u326p] using c951
    have u377n : a 377 = false := by simpa [u326p] using c963
    have u429n : a 429 = false := by simpa [u326p] using c987
    have u338n : a 338 = false := by simpa [u333p] using c1067
    have u386n : a 386 = false := by simpa [u333p] using c1068
    have u387n : a 387 = false := by simpa [u333p] using c1069
    have u390n : a 390 = false := by simpa [u333p] using c1071
    have u391n : a 391 = false := by simpa [u333p] using c1072
    have u392n : a 392 = false := by simpa [u333p] using c1073
    have u439n : a 439 = false := by simpa [u333p] using c1074
    have u440n : a 440 = false := by simpa [u333p] using c1075
    have u444n : a 444 = false := by simpa [u333p] using c1076
    have u328n : a 328 = false := by simpa using c1126
    have hf : False := by simpa [u325n, u329n, u330n, u331n, u332n, u335n, u377n, u378n, u380n, u381n, u382n, u383n, u384n, u386n, u387n, u388n, u436n] using c283
    exact hf
  have c1128 : a 327 = false ∨ False := by
    by_contra hn
    have u327p : a 327 = true := by
      have hx : ¬ (a 327 = false) := fun hh => hn (Or.inl hh)
      cases he : a 327 <;> simp [he] at hx ⊢
    have u333p : a 333 = true := by simpa using c484
    have u277n : a 277 = false := by simpa using c485
    have u281n : a 281 = false := by simpa using c486
    have u285n : a 285 = false := by simpa using c487
    have u325n : a 325 = false := by simpa using c488
    have u329n : a 329 = false := by simpa using c489
    have u337n : a 337 = false := by simpa using c490
    have u381n : a 381 = false := by simpa using c491
    have u385n : a 385 = false := by simpa using c492
    have u389n : a 389 = false := by simpa using c493
    have u437n : a 437 = false := by simpa using c494
    have u222n : a 222 = false := by simpa [u327p] using c503
    have u223n : a 223 = false := by simpa [u327p] using c513
    have u226n : a 226 = false := by simpa [u327p] using c522
    have u274n : a 274 = false := by simpa [u327p] using c530
    have u275n : a 275 = false := by simpa [u327p] using c537
    have u276n : a 276 = false := by simpa [u327p] using c543
    have u278n : a 278 = false := by simpa [u327p] using c548
    have u279n : a 279 = false := by simpa [u327p] using c552
    have u280n : a 280 = false := by simpa [u327p] using c555
    have u328n : a 328 = false := by simpa [u327p] using c558
    have u332n : a 332 = false := by simpa [u327p] using c559
    have u221n : a 221 = false := by simpa [u327p] using c570
    have u269n : a 269 = false := by simpa [u327p] using c582
    have u273n : a 273 = false := by simpa [u327p] using c594
    have u230n : a 230 = false := by simpa [u333p] using c735
    have u231n : a 231 = false := by simpa [u333p] using c736
    have u234n : a 234 = false := by simpa [u333p] using c737
    have u282n : a 282 = false := by simpa [u333p] using c738
    have u283n : a 283 = false := by simpa [u333p] using c739
    have u284n : a 284 = false := by simpa [u333p] using c740
    have u286n : a 286 = false := by simpa [u333p] using c741
    have u287n : a 287 = false := by simpa [u333p] using c742
    have u288n : a 288 = false := by simpa [u333p] using c743
    have u335n : a 335 = false := by simpa [u333p] using c744
    have u336n : a 336 = false := by simpa [u333p] using c745
    have u340n : a 340 = false := by simpa [u333p] using c746
    have u330n : a 330 = false := by simpa [u333p] using c852
    have u331n : a 331 = false := by simpa [u333p] using c853
    have u334n : a 334 = false := by simpa [u333p] using c855
    have u383n : a 383 = false := by simpa [u333p] using c858
    have u384n : a 384 = false := by simpa [u333p] using c859
    have u388n : a 388 = false := by simpa [u333p] using c860
    have u326n : a 326 = false := by simpa [u327p] using c873
    have u378n : a 378 = false := by simpa [u327p] using c885
    have u379n : a 379 = false := by simpa [u327p] using c886
    have u380n : a 380 = false := by simpa [u327p] using c887
    have u382n : a 382 = false := by simpa [u327p] using c888
    have u431n : a 431 = false := by simpa [u327p] using c891
    have u432n : a 432 = false := by simpa [u327p] using c892
    have u436n : a 436 = false := by simpa [u327p] using c893
    have u373n : a 373 = false := by simpa [u327p] using c952
    have u377n : a 377 = false := by simpa [u327p] using c964
    have u429n : a 429 = false := by simpa [u327p] using c988
    have u338n : a 338 = false := by simpa [u333p] using c1067
    have u386n : a 386 = false := by simpa [u333p] using c1068
    have u387n : a 387 = false := by simpa [u333p] using c1069
    have u390n : a 390 = false := by simpa [u333p] using c1071
    have u391n : a 391 = false := by simpa [u333p] using c1072
    have u392n : a 392 = false := by simpa [u333p] using c1073
    have u439n : a 439 = false := by simpa [u333p] using c1074
    have u440n : a 440 = false := by simpa [u333p] using c1075
    have u444n : a 444 = false := by simpa [u333p] using c1076
    have hf : False := by simpa [u226n, u273n, u274n, u276n, u277n, u278n, u279n, u280n, u282n, u283n, u284n, u325n, u329n, u330n, u331n, u332n, u335n] using c193
    exact hf
  have u333p : a 333 = true := by simpa using c484
  have u277n : a 277 = false := by simpa using c485
  have u281n : a 281 = false := by simpa using c486
  have u285n : a 285 = false := by simpa using c487
  have u325n : a 325 = false := by simpa using c488
  have u329n : a 329 = false := by simpa using c489
  have u337n : a 337 = false := by simpa using c490
  have u381n : a 381 = false := by simpa using c491
  have u385n : a 385 = false := by simpa using c492
  have u389n : a 389 = false := by simpa using c493
  have u437n : a 437 = false := by simpa using c494
  have u230n : a 230 = false := by simpa [u333p] using c735
  have u231n : a 231 = false := by simpa [u333p] using c736
  have u234n : a 234 = false := by simpa [u333p] using c737
  have u282n : a 282 = false := by simpa [u333p] using c738
  have u283n : a 283 = false := by simpa [u333p] using c739
  have u284n : a 284 = false := by simpa [u333p] using c740
  have u286n : a 286 = false := by simpa [u333p] using c741
  have u287n : a 287 = false := by simpa [u333p] using c742
  have u288n : a 288 = false := by simpa [u333p] using c743
  have u335n : a 335 = false := by simpa [u333p] using c744
  have u336n : a 336 = false := by simpa [u333p] using c745
  have u340n : a 340 = false := by simpa [u333p] using c746
  have u278n : a 278 = false := by simpa [u333p] using c849
  have u279n : a 279 = false := by simpa [u333p] using c850
  have u330n : a 330 = false := by simpa [u333p] using c852
  have u331n : a 331 = false := by simpa [u333p] using c853
  have u332n : a 332 = false := by simpa [u333p] using c854
  have u334n : a 334 = false := by simpa [u333p] using c855
  have u383n : a 383 = false := by simpa [u333p] using c858
  have u384n : a 384 = false := by simpa [u333p] using c859
  have u388n : a 388 = false := by simpa [u333p] using c860
  have u338n : a 338 = false := by simpa [u333p] using c1067
  have u386n : a 386 = false := by simpa [u333p] using c1068
  have u387n : a 387 = false := by simpa [u333p] using c1069
  have u390n : a 390 = false := by simpa [u333p] using c1071
  have u391n : a 391 = false := by simpa [u333p] using c1072
  have u392n : a 392 = false := by simpa [u333p] using c1073
  have u439n : a 439 = false := by simpa [u333p] using c1074
  have u440n : a 440 = false := by simpa [u333p] using c1075
  have u444n : a 444 = false := by simpa [u333p] using c1076
  have u328n : a 328 = false := by simpa using c1126
  have u326n : a 326 = false := by simpa using c1127
  have u327n : a 327 = false := by simpa using c1128
  have u380p : a 380 = true := by simpa [u328n, u326n, u327n] using c1125
  have u378n : a 378 = false := by simpa [u380p] using c904
  have u379n : a 379 = false := by simpa [u380p] using c911
  have u382n : a 382 = false := by simpa [u380p] using c918
  have u431n : a 431 = false := by simpa [u380p] using c921
  have u432n : a 432 = false := by simpa [u380p] using c922
  have u436n : a 436 = false := by simpa [u380p] using c923
  have u373n : a 373 = false := by simpa [u380p] using c956
  have u377n : a 377 = false := by simpa [u380p] using c968
  have u429n : a 429 = false := by simpa [u380p] using c992
  have hf : False := by simpa [u278n, u325n, u326n, u328n, u329n, u330n, u331n, u332n, u334n, u335n, u336n, u377n, u381n, u382n, u383n, u384n, u387n] using c237
  exact hf
end TruncatedSquare.Proof.DensityFourOneRup.Mask0
#print axioms TruncatedSquare.Proof.DensityFourOneRup.Mask0.contradiction
