Second implementation, written from the definitions in Sections 2 and 3 of the paper without the programs above.
indep_par.c   enumerates the 12-element Sidon subsets of [108] of weight below T, split by smallest element.
clique.c      reads those sets (12 points and a weight per line), drops sets meeting an excluded set R,
              and computes the maximum total saving over pairwise disjoint sets by exhaustive branch and bound.
indep13.c     counts the 13-element Sidon subsets of [108].
indep_eq.c    the case R empty and T = 241 in one process.
rows.txt      output for R = empty (T=241), A, B (T=260), A u (B+1) (T=270):
              1860/188, 3358/215, 3460/227, 544/153.
