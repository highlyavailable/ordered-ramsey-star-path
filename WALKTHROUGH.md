# The Ramsey proof in plain language

This explains the proof in [`paper/note.pdf`](paper/note.pdf) with small examples. Where the two differ, the note is the exact version.

## 1. The game

Put N dots in a row, numbered 1 to N. Join every pair of dots with a red or a blue edge.

**One rule:** each dot has at most one red edge going to its right, that is, to a larger number.

An opponent picks the red edges. You then look for a blue zigzag that closes in from both ends: a dot on the right, a dot on the left, the next one further in on the right, and so on. You may skip dots, but you always move inwards.

**Question:** how many dots must you skip in the worst case?

**Answer:** for N ≥ 2 dots, if you start on the right, exactly ⌊√(N−1)⌋. If you start on the left, exactly ⌊√N⌋. (⌊x⌋ means "round down".)

So with 100 dots, starting on the left, you always find a zigzag through 90 of them, and the opponent can stop you from getting 91.

The proof has two halves:
- **You can always do this well** (sections 2 to 4).
- **The opponent can stop you from doing better** (section 5).

Both halves use the zigzag that starts on the right. Section 6 gets the other one from it.

## 2. Walking inwards

Walk in from both ends, taking dots alternately on the right and on the left. Keep two counts:

- s = dots skipped on the left
- u = dots skipped on the right

The **offset** is s − u, and the **cost** is s + u.

The offset says which dots you are about to pair up. If it is 0, you pair 1 with N, 2 with N−1, and so on. If you skip a dot on one side, the pairs shift by one.

A red edge between dots z and w (z on the left) only matters if you are about to use it. That depends on your offset. Let r = z + w − N − 1. The edge blocks you only if your offset at that moment is r or r + 1:

- **Offset r:** you are on w and want to go to z. Skip z. Your offset becomes r + 1.
- **Offset r + 1:** you can go to z, but the next dot after it would be w. Skip w. Your offset becomes r.

Each costs one skipped dot. **At every other offset, this red edge does nothing.**

## 3. Send several walkers

This is the main idea. One walker can be unlucky, so send several at the same time, each with a different starting offset. A walker starting at offset j has skipped |j| dots before the walk begins, so it starts with cost |j|. (For j > 0, a red edge from dot j to dot N counts as well: the walker then also skips dot N.)

One red edge hits only the walkers at offsets r and r + 1. They swap places and each pays 1. Because they swap, no two walkers ever share an offset.

**Example.** N = 9, red edges 1–9, 2–7, 3–5, 4–7. Five walkers start at offsets −2 to 2. The table shows their costs.

| | walker −2 | walker −1 | walker 0 | walker 1 | walker 2 |
|---|---|---|---|---|---|
| start | 2 | 1 | 0 | 1 | 2 |
| red 1–9 (r = 0) | 2 | 1 | **1** | **2** | 2 |
| red 2–7 (r = −1) | 2 | **2** | 1 | **3** | 2 |
| red 3–5 (r = −2) | **3** | 2 | 1 | **4** | 2 |
| red 4–7 (r = 1) | 3 | 2 | **2** | 4 | **3** |

Walker 0 ends with cost 2. Its path is **9, 2, 8, 3, 7, 5, 6**: it skipped dot 1 because 1–9 is red, and dot 4 because 4–7 is red. That is 7 of the 9 dots, and ⌊√8⌋ = 2 skips is what the formula promises.

## 4. The opponent cannot stop every walker

**Claim:** if N ≤ k², some walker finishes with cost at most k − 1.

Use the walkers that start at offsets −(k−1) to k − 1. Suppose all of them finish with cost k or more. We count how much work that takes.

1. **Give each walker lives.** A walker with cost v has (k − v)/2 lives, rounded up, and none once v reaches k. With k = 3, the walkers above start with 1, 1, 2, 1, 1 lives, which is 6 in total. In general the total is k(k+1)/2.
2. **One red edge takes at most one life in total.** A walker's cost and offset are always both even or both odd. The two walkers that are hit stand on neighbouring offsets, so one has an even cost and the other an odd cost. Because of the division by 2, raising the cost by 1 removes a life in only one of these two cases.
3. **Few red edges can take a life.** Only edges whose left end z satisfies 2z ≤ N + k − 1 can do it. After that, r is so large that only walkers with no lives left can be hit. Each dot z has at most one red edge to its right, so there are at most (N + k − 1)/2 such edges.

To take every life, the opponent needs k(k+1)/2 ≤ (N + k − 1)/2. That simplifies to N ≥ k² + 1. So if N ≤ k², some walker keeps a life, and its cost is at most k − 1.

This is where the square root comes from: the number of lives grows like k², and the opponent has only about N/2 useful edges.

## 5. The opponent's best plan

**Claim:** if N ≥ k² + 1, the opponent can force every zigzag that starts on the right to skip at least k dots.

The opponent uses the first k(k+1)/2 dots, in blocks of sizes k, k − 1, …, 1.

- **Block 0 (k dots)** targets a walker that has skipped nothing on the left. Its red edges sit at offsets 0, −1, −2, …. To avoid skipping a left dot, you must skip one more right dot at each step. After k steps you have skipped k dots. The only way out is to skip a left dot.
- **Block 1 (k − 1 dots)** does the same to a walker that has skipped exactly one left dot. You must skip a second left dot, or reach k in total.
- **Each later block** does the same again. After the last block you have skipped at least k dots whatever you did.

If your path stops before the last block ends, it has left too many dots unused in the middle. The last displayed formula of Section 4 of the note counts them.

**Example.** k = 2 and N = 5. The red edges are 1–5, 2–3 and 3–4. The best zigzag that starts on the right has 3 dots, for example 3, 1, 2. It skips 2.

## 6. Starting on the left

Add one extra dot at the far right, joined to everything in blue. Use the result for the zigzag that starts on the right, then remove its first dot. What is left starts on the left. A similar trick with the opponent's plan shows that this is the best possible.

## 7. Back to Ramsey numbers

A Ramsey number asks the question the other way round: how many dots do you need before a zigzag on b dots is certain?

- The three-vertex star is one dot with two edges to its right. "No red star" is exactly the one rule in section 1.
- Starting on the left, N dots guarantee N − ⌊√N⌋. This number stays the same when N reaches a square and goes up by 1 otherwise. So for b ≥ 2 the answer is **the b-th number that is not a square**: 3, 5, 6, 7, 8, 10, … for b = 2, 3, 4, 5, 6, 7, ….
- Starting on the right, the same argument skips the numbers i² + 1 (2, 5, 10, …) instead.
