from fractions import Fraction as Q

# Audit the finite boundary regimes; the general tail follows algebraically.
small = [(j, (9*j-1)//7) for j in (2,3,4)]
assert small == [(2,2),(3,3),(4,5)]
assert all(4*r+4 <= 6*j for j,r in small)
assert Q(36,7)*5+4 <= 6*5 and Q(36,7)<6
assert 560*2>=720 and 560+384>=720 and 800>=720
assert 560+80<720 and 560+80*2>=720
assert 9+1+5==15 and 9<=15
assert Q(4*9,7)+9==Q(99,7)<15
assert Q(720,15)==48 and Q(48,2880)==Q(1,60)

# Independent bounded literal integer controls, not the argument for the tail.
controls=0
for j in range(1,32):
 for r in range(1,(9*j-1)//7+1):
  for u in range((720*j-560*r-1)//384+1):
   for p in range(max(0,9*j-5*r-u)):
    for opposite in range(r+1):
     raw = 80*p+400*(r-opposite)+560*opposite
     raw = max(raw,800*(r-opposite)+560*opposite,560*r)
     if raw+384*u>=720*j: continue
     assert 9*r+u+p+5 <= 15*j
     controls+=1
# Drop strict departure as a negative control: a spurious two-row opposite
# gap at j=1 would be permitted (raw 720), producing 16 > 15 rows.
assert 560+2*80==720 and 9+2+5==16
print('PASS width-fourteen bridge arithmetic:',controls,'positive controls and strict-boundary negative control')
