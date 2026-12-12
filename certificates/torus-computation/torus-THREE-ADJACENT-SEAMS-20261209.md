# Mathematical proof source

Intermediate lemmas; consult the final statement in the article for the full selected domain.

## Theorem
Let a>=5 be odd, b>=3 and m=2a,n=2b. Put L=a+2. If k>=1, k congruent b mod2 and
    k(a-2)<=b<=k(a+2),
there is an actual monochromatic disjunctive dominating set of mass (ab+k)/2. This strengthens the earlier two-block representability criterion using a,a+2 in torus-MONOCHROMATIC-STRIP-SPLICE-20261206.md. In particular let k0 be the least integer >= b/(a+2) congruent b mod2. Whenever k0(a-2)<=b, the monochromatic optimum is exactly (ab+k0)/2 by the prior row excess lower. All b>=((a-1)/2)(a-2) satisfy the new representability condition, so this is a uniform improved threshold (old sufficient threshold a^2-1 in half-length). Retain prior four-row construction and take minimum where applicable; no claim exact monochromatic law outside the new interval union.

**Unrestricted exact original families:**
- for all odd a>=5 and b=2a+2j, j=-2,-1,0,1,2, gamma_d(C_(2a) square C_(2b))=ab/2+1;
- for all odd a>=11 and b=3a+2j, j=-3,-2,-1,0,1,2,3, gamma_d(C_(2a) square C_(2b))=(ab+3)/2.
Transpose valid. Previously established k=2 j=0,1,2 and k=3 j=0,1,2,3 retained. The negative-offset families are added to the exact band; the two extreme negative offsets (b=2(a-2),3(a-2)) also follow immediately by repeating an already proved neighboring rectangle. The three nontrivial new splices b=2a-2,3a-4,3a-2 use the new seam. No claim these are the only near-area optimizers or entire unrestricted law.

## Proof: actual common pair of consecutive rows, not independent seam feasibility
Use physical x mod2a, row y. By torus-EVEN-SQUARE-PARITY-20261205.md, same-color selection is feasible iff every opposite-color vertex has a cardinal selected neighbor. Thus the relevant test depends only on three consecutive physical rows.

Write a=2h+1. The square block and long block of half-length a and a+2 already have exact masses (a^2+1)/2 and (a(a+2)+1)/2. In the earlier short formula, shifted coordinates are (x,y)=(u+2j-2,u-2j+2) mod2a, with u=0..a-1, j in A={1,..,h+1} for even u and B={0,h+2,..,2h} for odd u. On row y=2a-3, u=2i+1, j=i+3, so only i=h-1 is selected, at x=2a-1. On y=2a-2, u=2i,j=i+2, so i=0..h-1 is selected at x=2+4i. In the long formula y=b0(a+2)+r, indices J_r+b0, physical x=2(j+b0)-y. On y=2a+1 we have b0=1,r=a-1=2h,J={2h}, x=2a-1; on y=2a+2, r=a,J={1,3,..,2h-1}, x=2,6,..,2a-4. Hence both contain the exact ordered pair
    P={2a-1}, Q={2+4i:0<=i<h}.

For the shorter half-length a-2, take transpose of the old long block of width 2q, q=a-2=2h'+1 with h'=h-1 and period 2(q+2)=2a. Original rows y=b0*a+r (0<=b0<=1,0<=r<a) have selected x=2j-r-b0*q mod2q for j in J_r as in donor. The original column x=0 has only y=0: for even r=2k, j=2p,k<=p<=h', value 4p-2k ranges from r to 2q-2-r, so with b0=0 zero occurs only r=p=0, b0=1 would require odd q; for odd r=2k+1, j=2p+1,0<=p<=k-1, value 4p-2k+1 is odd and strictly between -q and q, so neither unshifted zero nor shifted q occurs. Original column x=-1 has precisely y=3 mod4, 3<=y<=2a-3: b0=0 requires odd r and 4p-2k+1=-1, hence k odd>=1, r=3 mod4; b0=1 requires even r and 4p-2k=q-1=2h', hence k congruent h' mod2, p=(h'+k)/2 and y=a+2k=3 mod4. These two ranges exhaust every specified y; the parity-excluded cases cannot contribute. Therefore the transposed block's consecutive rows x=-1,0 are ({3+4i:0<=i<h},{0}). Reverse row order (graph automorphism), translate x by -1, and rotate so first two rows are again P,Q. All three normalized words are in the same checkerboard color (odd x+y), have even lengths, and exactly the required mass.

Concatenate ANY number of these cyclic words, in any order, with this common first pair. Every original three-row test straddling a seam is a cyclic three-row test of the preceding word: its new first two rows equal the old first two rows. Other tests are unchanged. Consequently the entire concatenation is a genuine monochromatic cover, with no count-only seam assumption. For any b=k(a-2)+2r, 0<=r<=2k, choose floor(r/2) blocks a+2, r mod2 blocks a, and the remaining a-2. Total mass (ab+k)/2.

The old monochromatic lower is ceil(ab/2+b/(2(a+2)))=(ab+k0)/2. If any k represents b, minimal k0<=k and k0(a-2)<=b<=k0(a+2), so it too represents b. For the threshold, h=(a-1)/2. In each parity the intervals I_k=[k(a-2),k(a+2)] with step2 in b have no gap once k>=h-1: (k+2)(a-2)<=k(a+2)+2. The two starting k's h-1,h cover respective parities, so b>=h(a-2) is in their onward union. This proves the claimed all-length monochromatic domain, not a sampled threshold.

For k2, b even, area integer and a odd, original unrestricted exact-area rigidity excludes mass ab/2. The new upper is area+1 and matches. For k3,a>=11, b odd and b-a>=2a-6>2, so torus-ROUNDED-ODD-HALF-CLASSIFICATION-20261209.md excludes rounded area (ab+1)/2 for all these original sizes. New upper (ab+3)/2 matches. This uses the already verified unrestricted lower, not the monochromatic lower as an unrestricted proof.

