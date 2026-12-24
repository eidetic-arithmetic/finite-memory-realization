## A single affected start

In the notation of [the binary proof](binary.tex#L78), compare two fair completions of exactly the same prefix $w$, with their next bit at site $a$ respectively zero and one. Use identical remaining bits. Form both densities on the **same** interval ending at $a$. All eligible starts $t\le a-L-2$ and their payloads agree since their tests end at $t+L+1$. Any other start whose payload meets the interval lies in
$$
 [a-L-1,a-2]\cap\mathbb Z.
$$
This contains $L$ integers. Eligible starts are at least $L$ apart, so each list has at most **one** additional start. The two densities thus lie between $(1-\eta)D_0$ and $(1+\eta)D_0$ for the same positive preceding density $D_0$, whether or not a final factor is appended. The factor estimate follows by averaging the full-prefix bounds over each missing part of the past in its residue class.

Take expectations. If $A_b$ is the mean density with next bit $b$, the next-bit probability is $A_b/(A_0+A_1)$. The two endpoints occur at opposite extremes of the bounds. Thus
$$
 \frac{1-\eta}{2}\le \Pr(Y_{|w|+1}=b\mid Y_{1:|w|}=w)\le\frac{1+\eta}{2}.
$$
This includes the empty prefix. It strengthens inequality (3) of the binary manuscript. The output at $j$ reads the fair bits on $[j-L+1,j+L-1]$ and the interleaved symbols only on $[j-L+1,j-2]$. A $k$-dependent source gives a binary process with dependence range at most $\max(2L-2,(k+1)L-3)$. In particular $2L-2$ suffices when $k=1$.

