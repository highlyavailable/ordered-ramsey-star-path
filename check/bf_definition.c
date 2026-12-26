// Brute-force check of the path form for 2 <= N <= 9, straight from the definition.
// It does not use the proof.
//
// The vertices are 0, ..., N-1. A coloring has no red S_3^sc exactly when every vertex has
// at most one red edge to a larger vertex. For each such coloring, find the largest b with a
// blue ordered copy of P_b^alt, and the same for P_b^ralt. The smallest of these values over
// all colorings is the guaranteed path length, which is compared with the formula.
#include <math.h>
#include <stdio.h>
#include <string.h>

static int N;
static int red[12][12];
static int guaranteed[2];  // [0] for P^alt, [1] for P^ralt
static long colorings;

// Is the path on the vertices v[0] < ... < v[b-1] blue?
// P_b^alt visits v[0], v[b-1], v[1], v[b-2], ...; the mirror image is P_b^ralt.
static int is_blue(const int *v, int b, int mirror) {
    int previous = -1;
    for (int m = 0; m < b; m++) {
        int i = (m % 2 == 0) ? m / 2 : b - 1 - m / 2;
        if (mirror) i = b - 1 - i;
        if (previous >= 0 && red[previous][v[i]]) return 0;
        previous = v[i];
    }
    return 1;
}

// Longest blue path of each kind in the current coloring, over all vertex subsets.
static void evaluate(void) {
    colorings++;
    for (int mirror = 0; mirror < 2; mirror++) {
        int best = 0;
        for (int subset = 1; subset < (1 << N); subset++) {
            int v[12], b = 0;
            for (int i = 0; i < N; i++)
                if (subset >> i & 1) v[b++] = i;
            if (b > best && is_blue(v, b, mirror)) best = b;
        }
        if (best < guaranteed[mirror]) guaranteed[mirror] = best;
    }
}

// Choose the red edge from z to a larger vertex, or none, for z, z+1, ..., N-1.
static void choose(int z) {
    if (z == N) {
        evaluate();
        return;
    }
    choose(z + 1);
    for (int w = z + 1; w < N; w++) {
        red[z][w] = red[w][z] = 1;
        choose(z + 1);
        red[z][w] = red[w][z] = 0;
    }
}

int main(void) {
    for (N = 2; N <= 9; N++) {
        guaranteed[0] = guaranteed[1] = 99;
        colorings = 0;
        memset(red, 0, sizeof red);
        choose(0);
        int alt = N - (int)floor(sqrt(N) + 1e-9);
        int ralt = N - (int)floor(sqrt(N - 1) + 1e-9);
        int ok = guaranteed[0] == alt && guaranteed[1] == ralt;
        printf("N=%d colorings %ld: guaranteed alt %d (formula %d), ralt %d (formula %d) %s\n",
               N, colorings, guaranteed[0], alt, guaranteed[1], ralt, ok ? "OK" : "MISMATCH");
    }
    return 0;
}
