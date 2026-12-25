# Losing lengths of the remove-k-pins game past block 69

**What the programs compute.** `ksym.c` computes the Grundy values for all large
k at once, with lengths written as a*k + b. `kint.c` computes them for one k on
whole numbers.

**Which statement rests on them.** Part 2 of Proposition 6: a thirteenth losing
form 8255k - 2441 for every k >= 265 and a fourteenth, 11247k - 3475, for every
k >= 433. The twelve forms of the main theorem do not rest on these programs.

**How to run them.**

    cc -O2 -o ksym ksym.c
    ./ksym -C 2000 -q          # the twelve forms, 5 seconds
    ./ksym -C 9100 -q          # also the thirteenth, 9 minutes
    cc -O2 -o kint kint.c
    ./kint -k 300 -M 8256 -q   # one k, about 15 minutes

**Expected output.** `ksym` prints one line `ZERO` for each losing form, and
at the end `T_order`, the least k from which its result is valid.

**What was rerun, on 25 December 2026.** `ksym -C 9100` and `ksym -C 8255`: the
twelve forms and 8255k - 2441, valid for k >= 375 and k >= 349. `ksym -C 11400`
and `ksym -C 11270`: also 11247k - 3475, the last valid for k >= 433, as the
paper says. `kint` with `-M 8256` for k = 300 and for every k from 332 to 348:
each has exactly the thirteen losing lengths from k on. NOT rerun: `kint` for
k = 265 to 299 and 301 to 331, each about an hour on one processor.
