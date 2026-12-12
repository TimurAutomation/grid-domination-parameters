# Mathematical proof source

Intermediate lemmas; consult the final statement in the article for the full selected domain.

## Exact result
Every n>=3 is solved for (m,q)=(3,3..10),(4,3..5),(5,3), and by transpose. All12 selected families completed. This is new compared with fixed rectangle/all-q families and the all-width Lucas zero-slope classification. For each row below, define g(n)=gamma_q(P_m square P_n). Full state equality at j,j+p proves g(n+p)=g(n)+c for all n>=j. Finite prefix and periodic suffix arithmetic sharpen the scalar recurrence to (a,t,b) with g(n+t)=g(n)+b for every n>=a. The last column is the EXACT finite seed list at n=1..a+t-1; for larger n use k,r=divmod(n-a,t), g(n)=seed[a+r]+k*b (one-based seed). Values n1/2 included only for recurrence clarity; original domain n>=3. Period t is least eventual additive scalar period: the integer correction p*g(n)-c*n is p-periodic; any other eventual period also gives period gcd(t',p) on the tail; checked every divisor with integral slope increment.

| m | q | Full vector (j,p,c) | Scalar (a,t,b) | states |
|---:|---:|---|---|---:|
| 3 | 3 | (19,5,11) | (1,5,11) | 4096 |
| 3 | 4 | (18,9,26) | (7,9,26) | 15625 |
| 3 | 5 | (28,15,54) | (14,5,18) | 46656 |
| 3 | 6 | (35,6,26) | (27,3,13) | 117649 |
| 3 | 7 | (36,3,15) | (12,1,5) | 262144 |
| 3 | 8 | (33,12,69) | (9,4,23) | 531441 |
| 3 | 9 | (39,9,58) | (23,9,58) | 1000000 |
| 3 | 10 | (120,36,259) | (88,36,259) | 53867 |
| 4 | 3 | (24,10,28) | (19,10,28) | 65536 |
| 4 | 4 | (35,7,26) | (13,7,26) | 390625 |
| 4 | 5 | (35,7,32) | (27,7,32) | 1679616 |
| 5 | 3 | (20,3,10) | (1,3,10) | 1048576 |

Exact seed lists:
- (3,3): 3, 6, 8, 10, 12
- (3,4): 4, 8, 10, 14, 16, 19, 22, 25, 28, 31, 34, 37, 40, 42, 46
- (3,5): 5, 10, 13, 17, 20, 24, 27, 31, 35, 38, 42, 46, 49, 53, 57, 60, 64, 68
- (3,6): 6, 12, 15, 20, 24, 28, 33, 37, 42, 46, 50, 55, 59, 64, 68, 72, 76, 81, 85, 89, 94, 98, 102, 107, 111, 116, 120, 124, 128
- (3,7): 7, 14, 18, 24, 28, 33, 38, 44, 49, 54, 58, 64
- (3,8): 8, 16, 20, 27, 32, 38, 44, 50, 55, 61, 66, 72
- (3,9): 9, 18, 23, 30, 36, 42, 49, 56, 62, 68, 75, 81, 88, 94, 101, 107, 114, 120, 127, 133, 140, 146, 152, 159, 166, 172, 179, 185, 192, 198, 205
- (3,10): 10, 20, 25, 34, 40, 47, 54, 62, 69, 76, 83, 91, 98, 105, 112, 120, 126, 134, 141, 148, 155, 163, 170, 177, 184, 191, 199, 206, 213, 220, 227, 234, 242, 249, 256, 263, 270, 278, 285, 292, 299, 306, 314, 321, 328, 335, 342, 350, 357, 364, 371, 378, 386, 393, 400, 407, 414, 422, 429, 436, 443, 450, 458, 465, 472, 479, 486, 494, 501, 508, 515, 522, 530, 537, 544, 551, 558, 566, 573, 580, 587, 594, 602, 609, 616, 623, 630, 638, 645, 652, 659, 666, 674, 681, 688, 695, 702, 710, 717, 724, 731, 738, 746, 753, 760, 767, 774, 782, 789, 796, 803, 810, 817, 825, 832, 839, 846, 854, 861, 868, 875, 882, 890
- (4,3): 6, 8, 10, 12, 16, 19, 21, 24, 27, 30, 32, 36, 38, 41, 44, 47, 50, 52, 55, 58, 61, 64, 66, 69, 72, 75, 78, 81
- (4,4): 8, 10, 14, 16, 22, 25, 28, 32, 36, 40, 43, 48, 51, 54, 58, 62, 66, 69, 73
- (4,5): 10, 12, 17, 20, 27, 31, 35, 40, 45, 49, 53, 59, 63, 68, 72, 77, 82, 86, 91, 96, 100, 104, 110, 114, 118, 123, 128, 132, 137, 142, 146, 150, 156
- (5,3): 6, 9, 12

Examples: (3,3) g(n)=floor((11n+8)/5), all n>=3. (5,3) g(n)=floor((10n+8)/3), all n>=3. (3,7) g(n)=5n+4 for n>=12, consistent with the previously proved Lucas exact slope. No claim that period in n is a period in q.

## Exact complete full-column pair DP
For fixed m,q, clip weights at q, P={0..q}^m, V(B)=B+open vertical neighbors. State dp(A,B) includes all mass through current B, all earlier column receivers covered. Initially dp(0,B)=sum B, all others infinity. Appending C feasible exactly if A_i>=max(0,q-V(B)_i-C_i). Thus new dp(B,C)=sum C+minimum dp(A,B) over coordinatewise upper orthant. Tensor suffix minimum on each independent coordinate computes that exact min over every A, not pruning or solver heuristic. Start ghost0; end by appending zero-mass C=0 and take min over B. At n>=3 all pair states reachable by all-q intermediate; nonnegative finite costs normalized by subtracting global min. Same min-plus homogeneity as exact deficit-frontier proof. Exact full array comparison (hash only candidate) after independently recomputing earlier equality state from initialization. Alternate suffix implementation, reverse coordinate/individual digit sweep, exact literal orthant checks and independent brute small rectangles. Compare every transition of alternate implementation at initialization/early stages and equality anchor successor. Equality preserves all possible endpoints, so arbitrary future lengths, not observed values. All11 of first12 cases have full state equality by150 columns. q10 initially UNKNOWN despite exact finite values. No assumption of equal scalar outputs as sufficient. Native result includes all finite prefixes and observed q10 values. For q10 apply generalized deficit frontier (see demand-two-EXACT-DEFICIT-FRONTIER-20261208.md) with q10, 53,867 exact boundary states instead of 1,771,561 full pairs, 32.89-fold reduction; exact full state equality at120 and156, c259. All150 earlier full pair optima match. Scalar recurrence from88 by finite comparison. Exact literal general-q digit order w=0..q,r=0..q-w, base (q+1)(q+2)/2, same exact segment mapping. q10 proof no arbitrary-period assumption. Diagnostic cap/window not used as mathematical exclusion.

