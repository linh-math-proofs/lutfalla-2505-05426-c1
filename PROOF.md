# Recurrent sets of generalised Langton's ants can be horizontal strips

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/lutfalla-2505-05426-c1>
- **Source problem:** arXiv:2505.05426
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24962953>
- **Canonical files:** [`NOTE.pdf`](NOTE.pdf) · [`NOTE.tex`](NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
\title[Recurrent sets of generalised Langton's ants]{Recurrent sets of generalised Langton's ants\\ can be horizontal strips}

\author{Linh V. H. Le}
\address{Independent Researcher, USA}
\email{vhlinhle@gmail.com}
\urladdr{https://orcid.org/0009-0009-4743-5806}

\subjclass[2020]{37B15, 68Q80}

## Abstract

Lutfalla \cite{Lut} has conjectured that for every non-trivial generalised Langton's ant $w$ and for every initial configuration $C$, the set $\Rec_{w,C}$ of cells that are visited infinitely often is empty or equal to $\Z^2$. We exhibit initial configurations for which $\Rec_{w,C}$ is a horizontal strip: $\Z\times\{0,1,2,3\}$ in the case of the ant $LLR$, and $\Z\times\{1,2\}$ in the case of the original ant $LR$. In both cases the ant oscillates between two receding frontiers and the proof proceeds by induction on the oscillation period, resting on a finite number of explicit finite calculations. In addition to the self-contained proof below, the refutation of the conjecture by the ant $LLR$ (from the stated configuration it never leaves four rows and returns to the cell $(0,0)$ infinitely often) is machine-checked in Lean~4 using only standard axioms; the determination of the full recurrent set for $LLR$ and the result for $LR$ are proved below but are not part of the formalization.

## Statement and overview

Notations are those of \cite{Lut}. Fix a word $w=w_0\cdots w_{m-1}\in\{L,R\}^*$. A *configuration* is a triple $C=(c,(i,j),q)$ where $c\in\{0,\dots,m-1\}^{\Z^2}$ is the grid, $(i,j)\in\Z^2$ is the position of the ant, and \mbox{$q\in\{\uparrow,\rightarrow,\downarrow,\leftarrow\}$}$=\{(0,1),(1,0),(0,-1),(-1,0)\}$ is its heading. The transformation $T_w$ (one step of the ant~$w$) consists in reading the value $k=c_{i,j}$ of the current cell, changing the heading $q$ into its clockwise (resp.\ counterclockwise) neighbour if $w_k=R$ (resp.\ $w_k=L$), replacing the state of the current cell by $k+1 \bmod m$, and moving one cell in the direction of the new heading. We say that $w$ is *non-trivial* if it contains both letters $L$ and $R$. We denote by $\Rec_{w,C}\subseteq\Z^2$ the set of cells that the ant visits infinitely often along the orbit $(T_w^t(C))_{t\ge 0}$.

\begin{conjecture*}[{\cite[Section~5]{Lut}}]
For any non-trivial ant $w$ and any initial configuration $C$, the set $\Rec_{w,C}$ is either $\emptyset$ or $\Z^2$.
\end{conjecture*}

**Theorem.** 
Let $w=LLR$ and let $C^*$ be the configuration defined in Section~(sec:config). Along the orbit of $C^*$ the ant never leaves the four rows $\Z\times\{0,1,2,3\}$ and visits the cell $(0,0)$ infinitely often. Hence $(0,0)\in\Rec_{w,C^*}$ and $(0,-1)\notin\Rec_{w,C^*}$, and Conjecture~1 fails.

**Theorem.** 
In Theorem~(thm:main), $\Rec_{LLR,C^*}=\Z\times\{0,1,2,3\}$.

**Theorem.** 
Let $w=LR$ be Langton's original ant and let $D^*$ be the configuration defined in Section~(sec:LR). Then $\Rec_{LR,D^*}=\Z\times\{1,2\}$.

\medskip\noindent**Proof overview.** In both examples the grid $c$ is $0$ outside a horizontal strip and is periodic on the left and right of a few central columns. The ant oscillates: it runs across a *bulk* that has already been modified and then turns at a *frontier*, pushing the frontier outward by a bounded number of columns into the periodic tail before running back.

- *Checkpoints* (Proposition~(prop:check)). For the ant $LLR$ we construct a sequence of configurations $C_j$, $j\ge 0$, in which the ant is located at $(0,0)$ and the bulk on each side has period $8$ and length $8j+O(1)$, and we show that the orbit of $C^*$ visits every $C_j$ while staying inside the strip. This proves Theorem~(thm:main).

- *Shift rules* (Lemma~(lem:shift)). The passage from $C_j$ to $C_{j+1}$ takes $716+384j$ steps. It is obtained by concatenating nine calculations of bounded length and eight sweeps, where a sweep across $k$ bulk blocks is $k$ translated copies of one calculation (of length $36$ or $60$). This is the key: the induction step reduces to a finite verification, uniform in~$j$.

- *The recurrent set* (Lemma~(lem:parity)). A parity argument shows that all cells of the bottom row, the top row, and one row inward are recurrent. This proves Theorem~(thm:strip).

- *Langton's ant* (Section~(sec:LR)). The sweeps for the ant $LR$ are four-step zigzags in rows $1$ and $2$, and each turn at a frontier takes $24$ steps, so the entire induction can be verified by hand.

## The configuration \texorpdfstring{$C^*$
{C*} and the checkpoints}

In Sections~(sec:config)--(sec:rec), $w=LLR$: states $0$ and $1$ turn the ant counterclockwise and state $2$ turns it clockwise. All our configurations are $0$ outside the strip $\Z\times\{0,1,2,3\}$. A *column word* $u=u_0u_1u_2u_3\in\{0,1,2\}^4$ lists the states of the cells $(x,0),(x,1),(x,2),(x,3)$ of a column, and $\rv u=u_3u_2u_1u_0$. Let
\begin{align*}
(T_0,\dots,T_3)&=(1000,\,1012,\,2212,\,2020),\\
(B_0,\dots,B_7)&=(2002,\,1222,\,1212,\,0010,\,0000,\,0100,\,0200,\,0120),
\end{align*}
with the index of $T$ read modulo $4$ and the index of $B$ read modulo $8$.

\smallskip\noindent*The configuration $C^*$.* The ant is at $(0,1)$ and faces east. Column $x$ is $\rv{T_{-1-x}}$ for $x\le -1$; columns $0,1,2$ are $0012$, $2020$, $1220$; column $x$ is $T_{x-2}$ for $x\ge 3$.

\smallskip\noindent*The checkpoint $C_j$, $j\ge 0$.* The ant is at $(0,0)$ and faces south. Column $x$ is
\[
\begin{array}{ll@{\qquad\quad}ll}
\rv{T_{-1-x}} & \text{for } x\le {-11}-8j, & T_{x-2} & \text{for } x\ge 12+8j,\\[2pt]
2112 & \text{for } x={-10}-8j, & 2112 & \text{for } x=11+8j,\\[2pt]
\rv{B_{-2-x}} & \text{for } {-9}-8j\le x\le -3, & B_{x-3} & \text{for } 1\le x\le 10+8j,
\end{array}
\]
and columns $-2,-1,0$ are $2222$, $2102$, $2122$. Thus $C_j$ has the same tails as $C^*$ beyond the two *frontier* columns $2112$, and between the frontiers and the three central columns it has a *bulk* of period $8$; outside the columns $-2,\dots,3$ the grid of $C_j$ is invariant under the half-turn $(x,y)\mapsto(1-x,3-y)$. See Figure~(fig:config).

\begin{figure}[ht]
\centering
\begin{tikzpicture}[x=0.455cm,y=0.40cm,every node/.style={font=\scriptsize,inner sep=0pt}]
\fill[black!10] (-13,6) rectangle (0,10);
\fill[black!10] (3,6) rectangle (15,10);
\draw[black!45,line width=0.2pt,xstep=1,ystep=1] (-13,6) grid (15,10);
\cw{-13}{6}{0}{0}{0}{1}\cw{-12}{6}{0}{2}{0}{2}\cw{-11}{6}{2}{1}{2}{2}\cw{-10}{6}{2}{1}{0}{1}
\cw{-9}{6}{0}{0}{0}{1}\cw{-8}{6}{0}{2}{0}{2}\cw{-7}{6}{2}{1}{2}{2}\cw{-6}{6}{2}{1}{0}{1}
\cw{-5}{6}{0}{0}{0}{1}\cw{-4}{6}{0}{2}{0}{2}\cw{-3}{6}{2}{1}{2}{2}\cw{-2}{6}{2}{1}{0}{1}
\cw{-1}{6}{0}{0}{0}{1}\cw{0}{6}{0}{0}{1}{2}\cw{1}{6}{2}{0}{2}{0}\cw{2}{6}{1}{2}{2}{0}
\cw{3}{6}{1}{0}{1}{2}\cw{4}{6}{2}{2}{1}{2}\cw{5}{6}{2}{0}{2}{0}\cw{6}{6}{1}{0}{0}{0}
\cw{7}{6}{1}{0}{1}{2}\cw{8}{6}{2}{2}{1}{2}\cw{9}{6}{2}{0}{2}{0}\cw{10}{6}{1}{0}{0}{0}
\cw{11}{6}{1}{0}{1}{2}\cw{12}{6}{2}{2}{1}{2}\cw{13}{6}{2}{0}{2}{0}\cw{14}{6}{1}{0}{0}{0}
\draw[line width=0.9pt] (0.5,7.5) circle (0.40);
\draw[line width=0.8pt] (0,6) rectangle (3,10);
\foreach \y in {0,1,2,3} \node[left=2pt] at (-13,6+\y+.5) {$\y$};
\node[right=3pt] at (15,8) {\small $C^*$};
\foreach \x in {-12,-8,-4,0,4,8,12} \node at (\x+.5,5.4) {$\x$};
\fill[black!10] (-13,0) rectangle (-10,4);
\fill[black!28] (-10,0) rectangle (-9,4);
\fill[black!28] (11,0) rectangle (12,4);
\fill[black!10] (12,0) rectangle (15,4);
\draw[black!45,line width=0.2pt,xstep=1,ystep=1] (-13,0) grid (15,4);
\cw{-13}{0}{0}{0}{0}{1}\cw{-12}{0}{0}{2}{0}{2}\cw{-11}{0}{2}{1}{2}{2}\cw{-10}{0}{2}{1}{1}{2}
\cw{-9}{0}{0}{2}{1}{0}\cw{-8}{0}{0}{0}{2}{0}\cw{-7}{0}{0}{0}{1}{0}\cw{-6}{0}{0}{0}{0}{0}
\cw{-5}{0}{0}{1}{0}{0}\cw{-4}{0}{2}{1}{2}{1}\cw{-3}{0}{2}{2}{2}{1}\cw{-2}{0}{2}{2}{2}{2}
\cw{-1}{0}{2}{1}{0}{2}\cw{0}{0}{2}{1}{2}{2}\cw{1}{0}{0}{2}{0}{0}\cw{2}{0}{0}{1}{2}{0}
\cw{3}{0}{2}{0}{0}{2}\cw{4}{0}{1}{2}{2}{2}\cw{5}{0}{1}{2}{1}{2}\cw{6}{0}{0}{0}{1}{0}
\cw{7}{0}{0}{0}{0}{0}\cw{8}{0}{0}{1}{0}{0}\cw{9}{0}{0}{2}{0}{0}\cw{10}{0}{0}{1}{2}{0}
\cw{11}{0}{2}{1}{1}{2}\cw{12}{0}{2}{2}{1}{2}\cw{13}{0}{2}{0}{2}{0}\cw{14}{0}{1}{0}{0}{0}
\draw[line width=0.9pt] (0.5,0.5) circle (0.40);
\draw[line width=0.8pt] (-2,0) rectangle (1,4);
\foreach \y in {0,1,2,3} \node[left=2pt] at (-13,0+\y+.5) {$\y$};
\node[right=3pt] at (15,2) {\small $C_0$};
\foreach \x in {-12,-8,-4,0,4,8,12} \node at (\x+.5,-0.6) {$\x$};
\end{tikzpicture}
\caption{The strip in $C^*$ and in $C_0$ for $-13\le x\le 14$ (rows $y=0,\dots,3$ from bottom to top). The ant is on the circled cell, facing east in $C^*$ and south in $C_0$. Tails are shaded light, the frontier columns of $C_0$ dark; the framed columns are $0,1,2$ of $C^*$ and $-2,-1,0$ of $C_0$.}
\end{figure}

**Proposition.** 
Write $T=T_{LLR}$.

- [\textup{(a)}] $T^{353}(C^*)=C_0$.

- [\textup{(b)}] $T^{716+384j}(C_j)=C_{j+1}$ for every $j\ge 0$.

- [\textup{(c)}] During these steps the ant stays in the rows $0,1,2,3$.

Consequently the orbit of $C^*$ is at $C_j$ at time $t_j=353+716j+192j(j-1)$, for every $j\ge 0$.

**Proof (Proof of Theorem~(thm:main)).** 
By Proposition~(prop:check) the ant never leaves the rows $0,\dots,3$, and it is at $(0,0)$ at each of the times $t_0<t_1<\cdots$.

## Shift rules and the proof of Proposition~(prop:check
)

By a *pattern* we mean a finite word of columns, placed on consecutive columns of the strip, possibly with the ant on one of its columns in a prescribed row and direction.

**Lemma (Shift rule).** 
Let $U$ be a pattern carrying the ant, and let $X$, $Y$ be words of $p$ columns. Suppose that the ant, started on the pattern $UX$, stays on its columns and in the rows $0,\dots,3$ for $\tau$ steps, after which these columns carry the pattern $YU$. Then for every $k\ge 0$ the ant, started on $UX^k$, stays on its columns and in the rows $0,\dots,3$ for $k\tau$ steps, after which these columns carry $Y^kU$. The same holds with left and right exchanged: $X^kU$ becomes $UY^k$.

**Proof.** 
The ant reads and writes only the cells it visits. So the hypothesis applies to any configuration that contains the pattern $UX$, whatever the other cells are, and those are left unchanged. For $k\ge 1$ apply it to the factor $UX$ of $UX\cdot X^{k-1}$: after $\tau$ steps the columns carry $Y\cdot UX^{k-1}$, and we conclude by induction on $k$.

\begin{table}[ht]
\centering\small\setlength{\tabcolsep}{4.5pt}
\begin{tabular}{@{}rlrlr@{\hspace{2em}}rlrlr@{}}
\# & kind & steps & start & $\Delta x$ & \# & kind & steps & start & $\Delta x$\\
\hline
\rule{0pt}{2.4ex}
1 & centre & $9$ & $(0,0)\downarrow$ & $-1$ & 10 & out & $36j$ & $(-1,2)\leftarrow$ & $-8j$\\
2 & out & $36j$ & $(-1,2)\leftarrow$ & $-8j$ & 11 & frontier & $80$ & $(-1-8j,2)\leftarrow$ & $-16$\\
3 & frontier & $60$ & $(-1-8j,2)\leftarrow$ & $-12$ & 12 & back & $60j$ & $(-17-8j,2)\rightarrow$ & $8j$\\
4 & back & $60j$ & $(-13-8j,2)\rightarrow$ & $8j$ & 13 & centre & $116$ & $(-17,2)\rightarrow$ & $18$\\
5 & centre & $74$ & $(-13,2)\rightarrow$ & $13$ & 14 & out & $36(j+1)$ & $(1,0)\rightarrow$ & $8(j+1)$\\
6 & out & $36(j+1)$ & $(0,1)\rightarrow$ & $8(j+1)$ & 15 & frontier & $50$ & $(9+8j,0)\rightarrow$ & $9$\\
7 & frontier & $28$ & $(8+8j,1)\rightarrow$ & $6$ & 16 & back & $60(j+1)$ & $(18+8j,1)\leftarrow$ & $-8(j+1)$\\
8 & back & $60(j+1)$ & $(14+8j,1)\leftarrow$ & $-8(j+1)$ & 17 & centre & $65$ & $(10,1)\leftarrow$ & $-10$\\
9 & centre & $42$ & $(6,1)\leftarrow$ & $-7$ & & & & &
\end{tabular}
\medskip
\caption{The $17$ segments of the passage from $C_j$ to $C_{j+1}$: kind (computation around the central columns or at a frontier, sweep outward or back), number of steps, position and direction of the ant at the start, and horizontal displacement $\Delta x$.}
\end{table}

**Proof (Proof of Proposition~(prop:check)).** 
Part (a) is a direct computation of $353$ steps, during which the ant stays in the columns $-10,\dots,11$ and in the rows $0,\dots,3$.

For (b), fix $j\ge 0$ and cut the $716+384j$ steps that follow $C_j$ into the $17$ consecutive segments of Table~(tab:segments); the ant makes four excursions, to the left, right, left and right. The nine odd segments have a length that does not depend on $j$. Segments $1,5,9,13,17$ take place around the central columns and segments $3,7,11,15$ at a frontier; in each of them the ant stays on a pattern of at most $19$ columns which is the same for all $j$, up to a translation by a multiple of $8$ columns (the tails have period $4$). The eight even segments are sweeps through the bulk: each is an instance of Lemma~(lem:shift) with $p=8$ and with $k=j$ blocks on the left or $k=j+1$ blocks on the right, and the hypothesis of the lemma is a single computation of $\tau=36$ steps (outward) or $\tau=60$ steps (backward) on a pattern of at most $25$ columns. An outward sweep rewrites the bulk of its side into a second pattern of period $8$. The sweep back restores the original bulk pattern displaced by four columns outward, the turn at the frontier having absorbed four columns of the tail. After the two excursions on a side, its bulk has therefore gained one period and its frontier has moved by $8$ columns, two periods of the tail; this is $C_{j+1}$. The lengths add up to $524+(36+60)\bigl(2j+2(j+1)\bigr)=716+384j$ and the displacements to $0$.

What has to be checked is therefore finite and independent of $j$: the $353$ steps of (a); the nine fixed segments, $524$ steps in all; the eight one-block computations required by Lemma~(lem:shift), four of $36$ steps and four of $60$ steps; and the equalities between words of columns stating that the pattern left by each segment is the one on which the next segment starts, with $X^{j}$ or $X^{j+1}$ matched against the bulk. None of these computations leaves the rows $0,\dots,3$, which gives (c). All of them are carried out in the Lean formalization, where each computation is evaluated by the kernel. The formula for $t_j$ follows from (a) and (b) by summation.

## The recurrent set

The next lemma holds for every non-trivial ant; it sharpens the observation, recalled in \cite[Section~2]{GLR} and going back to \cite{BT}, that a recurrent set has no corner.

**Lemma.** 
Let $w$ be non-trivial, let $C$ be any configuration and let $p\in\Rec_{w,C}$. Then $\Rec_{w,C}$ contains a horizontal neighbour and a vertical neighbour of $p$, and it contains both horizontal neighbours of $p$ or both vertical neighbours of $p$.

**Proof.** 
The ant makes a quarter turn at every step, so its moves are alternately horizontal and vertical; and every move changes the parity of $i+j$. Hence the ant is at $p$ only at times of one parity, all moves into $p$ are along one axis $a$, and all moves out of $p$ are along the other axis $b$. Since there are infinitely many of each, $\Rec_{w,C}$ contains an $a$-neighbour and a $b$-neighbour of $p$. The state of $p$ increases by one modulo $|w|$ at each visit and $w$ contains both letters, so the ant turns left at $p$ infinitely often and turns right at $p$ infinitely often. If it leaves $p$ infinitely often towards each of the two $b$-neighbours, both are recurrent. Otherwise, from some time on it always leaves towards the same $b$-neighbour; then a visit with a left turn and a visit with a right turn must enter $p$ from opposite sides, so both $a$-neighbours are recurrent.

**Proof (Proof of Theorem~(thm:strip)).** 
By Theorem~(thm:main), $\Rec=\Rec_{LLR,C^*}$ is contained in the strip and contains $(0,0)$. Let $(x,0)\in\Rec$. Since $(x,-1)\notin\Rec$, Lemma~(lem:parity) shows that $(x-1,0)$, $(x+1,0)$ and $(x,1)$ are in $\Rec$. Hence rows $0$ and $1$ are contained in $\Rec$, and in the same way rows $3$ and $2$ are contained in $\Rec$ as soon as one cell of row $3$ is. Now the first nine steps after any checkpoint $C_j$ (segment~$1$ of Table~(tab:segments)) read only the columns $-2,-1,0$, which are $2222$, $2102$, $2122$ for every $j$, and applying the rule nine times shows that the ant visits successively
\[
(0,0),\ (-1,0),\ (-1,1),\ (-2,1),\ (-2,2),\ (-1,2),\ (-1,3),\ (0,3),\ (0,2)
\]
and arrives at $(-1,2)$. So $(0,3)$ is visited after every checkpoint, and $(0,3)\in\Rec$.

## Langton's ant

Now $w=LR$: state $0$ turns the ant counterclockwise and state $1$ turns it clockwise. Column words have five letters, for the rows $0,\dots,4$, and all configurations are $0$ outside these rows.

\smallskip\noindent*The configuration $D^*$.* The ant is at $(0,1)$ and faces east. Column $x$ is $10010$ for even $x\ge 2$, $11101$ for odd $x\ge 3$, $01010$ for $x=1$, $00010$ for $x=0$ and for odd $x\le -1$, and $01101$ for even $x\le -2$.

\smallskip\noindent*The checkpoint $D_k$, $k\ge 2$.* The ant is at $(0,1)$ and faces east. Column $0$ is $10101$. For $1\le x\le 2k-4$, column $x$ is $00101$ if $x$ is odd and $00110$ if $x$ is even; columns $2k-3$, $2k-2$, $2k-1$ are $01010$, $01100$, $10001$; for $x\ge 2k$ column $x$ is as in $D^*$. For $x\ge 1$, column $-x$ is the complement ($0\leftrightarrow 1$) of column $x$.

**Proposition.** 
Write $T=T_{LR}$. Then $T^{44}(D^*)=D_2$, and $T^{16k+24}(D_k)=D_{k+1}$ for every $k\ge 2$. During the first $44$ steps and the $16k+24$ steps that follow each $D_k$, the ant stays in the rows $0,\dots,4$; in the $16k+24$ steps following $D_k$ it visits every cell $(x,y)$ with $y\in\{1,2\}$ and $|x|\le 2k-2$, and visits the rows $0$, $3$, $4$ only in columns with $2k-3\le |x|\le 2k$.

**Proof.** 
The first claim is a direct computation of $44$ steps, in which the ant stays in the columns $-3,\dots,3$ and the rows $0,\dots,4$. For the rest we use two computations, both immediate from the rule.

*Zigzag.* If the ant is at $(x,1)$ facing east and the cells $(x,1),(x,2),(x+1,2),(x+1,1)$ have states $0,1,1,0$, then in four steps it visits these cells in this order, complements them, and arrives at $(x+2,1)$ facing east. If it is at $(x,1)$ facing west and the cells $(x,1),(x,2),(x-1,2),(x-1,1)$ have states $1,0,0,1$, then in four steps it visits these cells in this order, complements them, and arrives at $(x-2,1)$ facing west.

*Turn.* Let the ant be at $(a,1)$ facing east, let $(a,1),(a,2)$ have states $0,1$, and let columns $a+1,\dots,a+5$ be $01010$, $01100$, $10001$, $10010$, $11101$. Then its next $24$ moves are
\[
N\,E\,N\,E\,N\,W\,S\,E\,S\,W\,N\,E\,N\,E\,S\,E\,S\,E\,S\,W\,S\,W\,N\,W ,
\]
after which it is at $(a+2,1)$ facing west, the cells $(a,1),(a,2)$ have states $1,0$, and columns $a+1,\dots,a+5$ are $01001$, $01010$, $01010$, $01100$, $10001$. The rows $0,3,4$ are visited only in columns $a+1,\dots,a+4$.

Start from $D_k$. In columns $0,\dots,2k-4$ the rows $1,2$ hold $0,1$, so $k-2$ eastward zigzags bring the ant to $(2k-4,1)$. The Turn applies with $a=2k-4$. After it, the rows $1,2$ of columns $1,\dots,2k-2$ hold $1,0$, and $k-1$ westward zigzags bring the ant to $(0,1)$ facing west and restore $0,1$ in these rows. This excursion takes $4(k-2)+24+4(k-1)=8k+12$ steps and reads no cell with $x<0$ and, in column $0$, only $(0,1)$ and $(0,2)$, which now hold $1,0$. The columns $x\ge 1$ are now those of $D_{k+1}$.

Reflecting in the axis $x=0$ and complementing all states commutes with $T$ as long as the ant stays in the rows $0,\dots,4$, because each of the two operations exchanges left and right turns. By the definition of $D_k$, this symmetry maps the situation at the start of the first excursion (the half-strip $x\ge 1$, the cells $(0,1),(0,2)$, the ant) to the situation now reached. The next $8k+12$ steps are therefore the mirror image of the first excursion, and they end in $D_{k+1}$. The statements on visited cells follow from the description of the excursion.

**Proof (Proof of Theorem~(thm:LR)).** 
By Proposition~(prop:LR) the ant never leaves the rows $0,\dots,4$. A cell of row $0$, $3$ or $4$ in column $x$ is visited only during the first $44$ steps and after the checkpoints $D_k$ with $2k-3\le |x|\le 2k$, hence finitely often. A cell $(x,y)$ with $y\in\{1,2\}$ is visited after every checkpoint $D_k$ with $2k-2\ge |x|$, hence infinitely often.

## Verification and Acknowledgments

The large language models Google Gemini 4 (Carbon, Neon) and Anthropic Claude (Fable 5.2, Opus 5.5), computational search scripts, and the Lean 4 proof assistant were used in developing, formally verifying, and preparing this note. Theorem~(thm:main) (that for $w=LLR$ from $C^*$, the ant remains within rows $0,\dots,3$ and visits $(0,0)$ infinitely often, refuting Conjecture~1) is machine-checked in Lean 4 using only standard axioms; the formalization and verification scripts are publicly archived at <https://github.com/linh-math-proofs/lutfalla-2505-05426-c1>. Theorem~(thm:strip) (the equality $\Rec_{LLR,C^*}=\Z\times\{0,1,2,3\}$) and Theorem~(thm:LR) (the ant $LR$) are proved in Sections~(sec:rec) and~(sec:LR) and are not part of the formalization.

## References

- **[BT]** L.~A.~Bunimovich and S.~E.~Troubetzkoy, *Recurrence properties of Lorentz lattice gas cellular automata*, J.\ Stat.\ Phys.\ **67** (1992), 289--302.

- **[GLR]** A.~Gajardo, V.~Lutfalla and M.~Rao, *Ants on the highway*, Nat.\ Comput.\ **24** (2025), 497--509; arXiv:2409.10124.

- **[Lut]** V.~Lutfalla, *Sideways on the highways*, arXiv:2505.05426v1, 2025.
