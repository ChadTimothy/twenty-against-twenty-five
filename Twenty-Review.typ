#set document(title: "Twenty against twenty-five", author: "AI-generated review draft")
#let ink = rgb("#162945")
#let teal = rgb("#006e69")
#set page(paper: "a4", margin: (x: 23mm,y: 23mm), header: context [
  #set text(size: 8pt, fill: teal, weight: "bold")
  PARTIZAN OCTAL GAMES   /   MIXED SUPPORTS #h(1fr) COMBINATORICS    •    28 DECEMBER 2026
  #v(-5pt)
  #line(length: 100%,stroke: 0.5pt + teal)
],footer: context [
 #set text(size: 9pt, fill: ink)
 AI-generated draft for mathematical review  #h(1fr) #counter(page).display("1 / 1", both: true)
])
#set text(font: "Libertinus Serif",size:12.1pt,fill:ink)
#set par(justify:true,leading:0.69em)
#show heading: set text(fill:teal)
#show link: set text(fill:teal)
#let sub(s) = block(above: 13pt,below:6pt,text(size:14pt,weight:"bold", fill:teal,s))

#let panel(body) = block(fill:rgb("#e9f5f2"),inset:11pt,width:100%,body)
#let tab(cols,..cells) = table(columns:cols,inset:5pt,align:left+horizon,
  stroke:0.5pt+white,fill:(i,j)=>if j==0 {rgb("#d5eeea")} else if calc.even(j) {rgb("#f0f4f7")} else {white},..cells)

#text(size:25pt, weight:"bold")[Twenty against twenty-five]
#v(4pt)
#text(size:14pt,fill:teal)[An exact outcome rule and all mixed supports for 0.41 : 0.13]
#v(8pt)

*Abstract.* A pair of heaps beyond the published search range puts this game in the properly partial budgetary class. We determine the winner for every finite position and every starting player. We also determine the full quotient under addition of arbitrary further heaps. A single integer counter suffices to compute outcomes. The unique largest mixed support contains exactly two residue classes modulo four in its tail.

#sub[1  ·  A missed pair]
The partizan octal game 0.41 : 0.13 is one of the 46 entries of Liang’s Problem 8.1 \[1\]. Play is normal. The player without a move loses. Write $G_h$ for one heap of $h$ tokens, and add heaps by allowing a move in any one of them.

- Left may delete a heap of size two. From any larger heap Left removes one token and splits the remainder into two nonempty heaps.
- Right deletes a heap of size one or two, or removes two tokens from a larger heap and leaves one heap.

#panel[
*Theorem 1.* For all nonnegative $m,n$, the outcome of $m G_25+n G_20$ is a Left win for $m>n$, a Right win for $m<n$, and a second-player win for $m=n$. Moreover, 25 is the least size bound admitting a pair with a mixed budget in this game.
]

A mixed budget assigns integers of both signs to heap sizes on its domain. For every position supported there, positive, negative and zero totals must give exactly the three outcomes above. Liang’s pair scan in §5.1 tested sizes at most 13. Theorem 1 explains why the game escaped it. We prove the theorem as a consequence of the all-position rule. The domain result in §6 excludes even a cofinite mixed budget. This gives alternative (i) in Problem 8.1 and a positive instance of semilinear recognition in Problem 8.2.

#pagebreak()
#sub[2  ·  The score and the bit]
There are two exceptional sets. Call all other sizes ordinary.
$ A={1,3,6,8,13}, quad B={5,10,15}. $
A heap in $B$ carries a mark $b=1$ at size 10 and $b=0$ otherwise. Assign each ordinary heap a score $q$ and a bit $e$ as follows.
#tab((0.55fr,0.55fr,6fr),
 [*$q$*],[*$e$*],[*Ordinary sizes below 49*],
 [0],[0],[4, 7, 11, 14, 17, 18, 21, 24, 27, 28, 31, 34, 38, 41, 48],
 [0],[1],[2, 9, 12, 16, 19, 22, 23, 26, 29, 33, 36, 43],
 [−1],[0],[20],
 [1],[0],[25, 35, 45],
 [1],[1],[30, 40],
 [2],[0],[32, 42],
 [2],[1],[37, 47],
 [3],[0],[39],
 [3],[1],[44],
 [4],[0],[46])
For $h>=49$ set
$ q(h)=cases((h-43)/2 quad & h " odd",(h-48)/2 quad & h " even"),
quad e(h)=(q(h)+h) mod 2. $
Sum the ordinary scores to get $Q$ and add their bits modulo two to get $p$. Use $⊕$ for addition of bits. Let $F$ mean Left wins starting and $S$ mean Left wins second.

#panel[
*Theorem 2.* In the presence of any $A$ or at least two $B$ heaps, $F$ and $S$ are both false. With no $A$ and exactly one $B$ heap of mark $b$,
$ F <=> Q>=2(p ⊕ b), quad S " is false". $
On ordinary positions, including the empty position,
$ F <=> Q>=1-2p, quad S <=> Q>=2p. $
]

For example, size 25 alone scores $(1,0)$ and wins either way for Left. Size 30 scores $(1,1)$ and wins for the player who starts. Combining 25 and 20 gives $(0,0)$ and a second-player win. The same calculation proves the outcome assertion of Theorem 1 once Theorem 2 is proved.

#pagebreak()
#sub[3  ·  Move calculations]
Call a replacement ordinary if every heap it leaves is ordinary. Deletion counts as ordinary with score and bit $(0,0)$.

For each ordinary heap $h$ with label $(q,e)$ and each bit $p$, define $T_p$ as the minimum of
$ q-a + 2(p ⊕ e ⊕ c) $
over ordinary Left replacements, labelled $(a,c)$ by summation. An empty minimum is $+∞$. With an ordinary Right replacement labelled $(a,c)$, define
$ U_p=q-a+1-2(p ⊕ e ⊕ c). $
The only other Right replacements of ordinary heaps are single $B$ heaps, in which case $q=0$ and $e$ is the new mark. Set $U_p=2p$ then. Thus a Left move here leaving $S$ true is possible exactly when $Q>=T_p$, and Right’s move leaves $F$ true exactly when $Q>=U_p$, using the formulas of §2 on the children.

*Local tests.* The following inequalities contain all the ordinary move information needed. The first row is unconditional.
#align(center)[#tab((3fr,2fr,2fr),
 [*Condition*],[*Left*],[*Right*],
 [Every ordinary heap],[$T_p>=1-2p$],[$U_p<=2p$],
 [$q<0$],[$T_p=1-2p$],[$U_0=0$],
 [$q>0$],[$T_0<=q$],[$U_p=2p$],
 [$e=1$],[$T_1<=q$],[ ],
 [$e=1$ and $q=0$],[ ],[$U_1>=1$])]

No $A$ heap has an ordinary Left replacement. Its Right replacement is empty, an $A$ heap, or a single ordinary heap labelled $(0,0)$. For every $B$ heap the ordinary Left replacements have label $(0,b)$ and at least one exists. Its Right replacement is in $A$.

For instance, every ordinary Left replacement of size 20 has label $(0,1)$. One witness is $2+17$. The Right replacement is 18 with label $(0,0)$. Hence $(T_0,T_1)=(1,-1)$ and $(U_0,U_1)=(0,-2)$.

#pagebreak()
#sub[4  ·  Checking every size]
Here is a finite verification of the local tests. For $1<=h<=105$ take the labels of §2. Form sets of replacements using the following loop. The file #raw("verify_twenty.py") gives the complete calculation with integer arithmetic.

#block(fill:rgb("#eff3f6"),inset:10pt,width:100%)[#raw("for h = 1,...,105\n    left = { (i,h-1-i) for i = 1,...,h-2 }\n    if h == 2 add the empty replacement to left\n    right = empty if h <= 2, else (h-2)\n    discard nonordinary replacements from left\n    if h in A or B check its exceptional tests\n    otherwise for p = 0,1\n        compute T and U from these replacements\n        check every applicable row of the table",block:true)]

*Why the loop stops.* For $h>=106$ compare the heap to size $h-4$. Their scores differ by two, with unchanged bit. Both scores are positive. The Right replacements are ordinary and their scores also differ by two with unchanged bit, so $U_p$ is unchanged.

In every split from $h$ the two parts sum to at least 105. One part is at least 53, and subtracting four from that part keeps it in the tail. In reverse any split from $h-4$ has a part at least 49 which can be increased by four. Thus ordinary splits correspond in both directions with score shifted by two and bit unchanged. The sets of expressions minimized in $T_p$ coincide. The inequalities of §3 continue to hold, since the upper bounds involving $q$ only increase. Induction on $h$ now proves every local test.

*Additional checks.* For a separate test the program also computes raw outcomes by recursion on positions. It checks all 81,156 multisets through total size 35 and all singleton sizes through 65. These tests use the original moves and verify both starting players. Neither the induction nor the local thresholds depend on the results of these additional checks.

#pagebreak()
#sub[5  ·  Proof of Theorem 2]
Induct on the number of tokens. The empty position satisfies the rule. At a nonempty position $F$ requires some Left move leaving $S$, and $S$ requires every Right move to leave $F$.

*Exceptional positions.* In the presence of $A$, Left cannot leave an ordinary position. This makes $F$ false by induction. For $S$, if another heap exists, Right plays on it and leaves $A$ present. A lone $A$ heap has the Right replacement described in §3, which also leaves $F$ false. If there is a $B$ heap, Right can leave an $A$ heap. For Left to win starting, the only possibility in that case is exactly one $B$ heap, no $A$ heap, and an ordinary replacement of that $B$. The bit changes by its mark. This gives precisely the stated condition.

*Ordinary positions, Left starts.* All $T_p$ are at least $1-2p$. Suppose now $Q>=1-2p$. If a negative score occurs, its heap attains this threshold exactly. Otherwise all scores are nonnegative. When $p=0$ we have $Q>=1$, so choose a heap of positive score $q$. Its $T_0<=q<=Q$. When $p=1$ choose a heap with bit one. Its $T_1<=q<=Q$.

*Ordinary positions, Right starts.* If $Q>=2p$ then all $U_p<=Q$. Conversely suppose $Q<2p$. If $p=0$, there must be a negative score. That heap has $U_0=0>Q$. If $p=1$ and a positive score occurs, that heap has $U_1=2>Q$. Otherwise $p=1$ with all scores nonpositive. Choose a heap with bit one. Its score is zero since the only negative ordinary score occurs at size 20 with bit zero. Therefore $U_1>=1>Q$. In each case Right can leave $F$ false, proving the rule. #h(1fr) $square$

#sub[6  ·  All mixed supports]
A position is a second-player win exactly when it is ordinary with $(Q,p)=(0,0)$. Every size in a mixed support occurs in a zero-budget position. For a nonzero weight, use copies of an opposite-signed weight in the cancelling ratio. For a zero weight, use the singleton. Thus the support is ordinary.

#pagebreak()
#sub[6  ·  All mixed supports, continued]
Only size 20 is an ordinary Right win from both starts. It must occur and have negative weight. Every nonzero coefficient must have the same sign as its score, and a zero coefficient requires score and bit zero. A positive coefficient at size $h$ forces
$ f(h)= -q(h) f(20), $
by the cancelling ratio and the second-player test. Consequently all weights are proportional to $q$. Now $h$ together with $q(h)$ copies of 20 has zero weight, forcing $e(h)=0$.

Conversely, with every bit zero, the score itself is a budget. This proves the following complete description.

#panel[
*Theorem 3.* The unique largest mixed support is the set of ordinary sizes with bit zero. Its mixed subdomains are exactly the subsets containing 20 and at least one positive score. Every mixed budget is a positive integer multiple of the score.
]

The first positive score with bit zero occurs at 25. In the tail the bit vanishes for $h ≡ 0,1 mod 4$ and is one otherwise. Thus this game is properly partial and has no cofinite mixed support, proving the remaining assertions of §1.

*The game values.* Put $U=G_25$. Then $U>0$, $G_20=-U$ and $G_2=ast={0 ∣ 0}$. For every ordinary heap,
$ G_h=q(h) U+ e(h) ast. $
Indeed, add the opposite score using copies of 20 or 25, and a two if the bit is set. This leaves outcome P and hence value zero in the order of short games. Star is self-inverse. The unit $U$ is precisely $arrow.t={0 ∣ ast}$. The direct comparison in the verification script adjoins $arrow.t$ to size 20 and its negative to size 25, and verifies that the player to move loses in both sums. Its recursion uses just the displayed options. In particular the largest mixed support here is exactly Liang’s $D_(arrow.t)$, since any additional integral multiple could be added while retaining a mixed budget.

#pagebreak()
#sub[7  ·  The exact quotient under addition]
Identify two positions if every addition of further heaps gives the same outcome for both starting players. Write $C=ZZ times (ZZ / (2 ZZ))$, using ordinary addition of scores and addition modulo two of bits. The following is the entire quotient.

#align(center)[#tab((2.8fr,2fr),
 [*Position*],[*Class*],
 [All ordinary],[$(Q,p) in C$],
 [Exactly one $B$, no $A$],[$beta+(Q,p ⊕ b)$],
 [Any other],[$⊥$])]
Use the addition law of $C$, with $beta+beta=⊥$ and $⊥$ absorbing. Theorem 2 makes these classes sufficient. Every element of $C$ is realizable using 20, 25 and 2, and a five supplies $beta$.

To see minimality, any ordinary class has a unique ordinary translate giving a second-player win. No other class has such a translate. For $beta+(Q,r)$, adding $(x,y)$ gives a next-player win exactly at
$ x>=2(r ⊕ y)-Q. $
The ordered pair of thresholds at $y=0,1$ determines both $Q$ and $r$. It also distinguishes every such class from $⊥$, which can never give a next-player win.

#sub[8  ·  One counter]
Read unary heaps separated by a delimiter. Finite control records the exceptional status and the accumulated bit. It tracks the current run exactly up to 48 and thereafter modulo four. Give exceptional and empty heaps score zero. Emit the difference of consecutive scores on each token. Past size 49 these differences alternate $-2,+3$. At a separator record the exceptional status and bit and reset the run. Close the last run by an end marker. Empty runs contribute nothing.

Only the accumulated integer is unbounded. For every finite state, each outcome test is a Boolean combination of half-lines, hence semilinear. No outcome DFA suffices. On a block of 25-heaps followed by a block of 20-heaps, the second-player test is equality of the block counts. Prefixes of distinct counts of 25-heaps are separated by appending the matching number of 20-heaps.

#pagebreak()
#sub[9  ·  What Lean verifies]
The formal proof uses Lean 4.37.1 and its core library. Run #raw("sh replay_twenty.sh") with both #raw("lean") and #raw("leanchecker") on the search path. The script compiles and replays the thirteen modules in a temporary build directory. The first eight are listed below. The recorded output is in #raw("Twenty-replay.txt").

#tab((2.6fr,5fr),
  [*File*],[*Role*],
  [#raw("Twenty.lean")],[The score table and kernel-checked finite tests through 105],
  [#raw("Tail.lean")],[Both directions of the split correspondence and all local tests for unbounded sizes],
  [#raw("Context41.lean")],[Legal moves in arbitrary lists, strict decrease, score addition and selection of a heap],
  [#raw("Play41.lean")],[Left’s move test in the presence or absence of exceptional heaps],
  [#raw("Outcome41.lean")],[Right’s move test and induction proving Theorem 2],
  [#raw("Mixed41.lean")],[The zero-budget argument and uniqueness of the weights up to scale],
  [#raw("Support41.lean")],[Theorems 1 and 3, including the two residue classes],
  [#raw("Machine41.lean")],[The counter algorithm on every binary word])

*Correspondence.* Each $A$ contributes two units to the variable #raw("W"), each $B$ one. The bit sum #raw("E") includes the marks of all $B$ heaps. This matters only when there is one such heap and no $A$. The function #raw("game") uses a fuel bound equal to the token count. All moves strictly decrease that count. A position is a list, and a permutation may place any selected heap first. The theorem #raw("Twenty.outcomes") evaluates both starting players on every list of positive sizes.

Theorems #raw("Twenty.pair"), #raw("Twenty.minimum"), #raw("Twenty.criterion"), #raw("Twenty.unique") and #raw("Twenty.tail") concern the mixed supports. The theorem #raw("Twenty.Machine.machine") handles the counter, including the last run. Control bounds are shown in #raw("bounded_next"). Five additional modules connect this development to the rules and conclusions of §§6–8.

#pagebreak()
#sub[10  ·  Five additional formal checks]
*Classification.* In #raw("Classification41.lean"), #raw("Twenty.properly_partial") combines three results. The pair 20 and 25 admits a mixed budget. No pair with smaller maximum works. For every mixed support and every cutoff $n$, the size $4n+50$ is outside the support, by the tail formula. Thus the support cannot be cofinite.

*From digits to moves.* In #raw("Digits41.lean"), the low three bits of each octal digit allow zero, one and two surviving heaps respectively. Their sizes must be positive and account for every token left after removal. #raw("Twenty.Digits.moves") proves equivalence to the move relation on every valid position. Both orders of a split are allowed, without changing the winner.

*The unit.* In #raw("Unit41.lean"), #raw("Twenty.Unit.up_cancels") shows that neither player wins moving first on $G_20 + arrow.t$. Assign the extra component three tokens of fuel. Its options consume it or replace it by a two. Either move strictly lowers the bound, as does every ordinary move. Thus 23 steps suffice.

If Left removes the extra component, Right wins on 20. If Left splits 20, Right changes the extra component to star. The lemma #raw("split_check") verifies that Left then loses on each of the 18 ordered splits with a two added. If Right starts by making star, Left wins on the pair 2 and 20. If Right plays 20 to 18, Left removes the extra component and wins. The passage from the second-player test to equality in the group of short games still uses the standard zero criterion in \[2\].

*Distinguishing contexts.* In #raw("Quotient41.lean"), #raw("Twenty.Quotient.exact_classes") identifies equality of both outcomes in all valid appended contexts with equality of the classes of §7. The lemma #raw("realize") supplies representatives of both nonabsorbing families. A single heap of size one realizes the absorbing class.

#panel[
*Finite test for any proposed automaton.* A deterministic recognizer with $k$ states must give a wrong answer to the second-player question on some valid word of length at most $47 k + 46$.
]

In #raw("Nonregular41.lean"), #raw("Twenty.Nonregular.short_error") uses prefixes of $i+1$ terminated runs of 20 and suffixes of $j+1$ runs of 25 with no final separator. For $0 <= i,j <= k$ the length is $21 i + 26 j + 46$. Two distinct prefixes reach the same state. A suffix matching one prefix forces different correct answers by Theorem 1. This bound is sufficient. Its optimality is open here.

#pagebreak()
#sub[11  ·  Reproduction and scope]
Run #raw("python3 verify_twenty.py") with Python 3.10 or later and assertions enabled. No extra packages are required. The recorded results are in #raw("Twenty-check.txt").

*Local verification.* The function #raw("score") is the size table of §2. The functions #raw("left") and #raw("right") generate the legal replacements. The local comparisons in §3 use only these three functions, addition and the minimum over Left’s ordinary replacements. In particular the finite verification at small sizes does not assume the outcome rule.

*Additional tests.* The function #raw("wins") recursively evaluates the original game tree, with sorted tuples as keys. It uses no score information. The function #raw("with_up") adds one independent short game in the comparison of §6. On a move there, the new component is either empty or a size-two heap. The latter is exactly star under both players’ rules.

*Scope.* This proves the mixed-budget classification and a one-counter outcome rule for the single game 0.41 : 0.13, up to exchanging the players. It does not classify the entire list of 46 games. The computation is independently reproducible. No claim of priority, peer review or prize eligibility is made.

#sub[References]
\[1\] K. Liang, #link("https://arxiv.org/pdf/2612.33204v1#page=19")[The Budgetary Hierarchy of Partizan Octal Games], §§2, 5.1 and 6.1, Problems 8.1 and 8.2.

\[2\] J. H. Conway, _On Numbers and Games_, second edition, A K Peters, 2001. The game-value interpretation in §6 uses the zero criterion and disjunctive addition of short games.

\[3\] Matthew-Eucaristo, #link("https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/octal-up-tail")[A common infinitesimal tail resolves three octal games]. A related one-counter method for different code pairs uses multiples of up and an optional star.

#v(12pt)
#text(size:10pt, fill:teal)[AI-generated research draft • 28 December 2026]
