# Does transport between contacts determine an orientation?

Two contacts on Ω admit a lossless reciprocal connection. With the second external input silent, the stationary reflection at the first contact vanishes. Adding a reflection of the returning internal mode changes the stationary amplitude ratio to −24/25. Both constructions preserve the energy pairing. Thus energy preservation and the specified path alone leave the relative sign undetermined. Requiring exactly inverse transport fixes the first case.

## The path and its ports

Use the two edge-disjoint cuts at a common node. Write U and X for the unit external modes and V and Y for the internal modes of squared norm 7/64. At the first contact the incoming coefficients a and b give

$$
y=ca+db,\qquad v=cb-2a,\qquad c=-3/4,\quad d=7/32.
$$

Here $c^2+2d=1$. The second contact takes $(0,v)$ to $(dv,cv)$. The matching of the ports is a choice. For any nonnegative integer n, exchange V with a packet of seven equal coefficients 1/8, shift the packet n times along the bilateral Ω shift and exchange the arriving packet with Y. The return uses the inverse operations in reverse order. Both maps fix U and X. The construction measures length in shift steps and assigns no physical duration to a step.

The resulting round trip sends $aU+bV$ to $yU+dvX+cvV$. A separate reflection in the hyperplane perpendicular to V changes the final term to $-cvV$. The two operators preserve the pairing on the entire completion. This additional operation changes the experiment at fixed port coordinates. Merely changing the sign used to label the internal port consistently in both directions cancels from the response.

## Stationary and initially empty paths

Let $\sigma$ denote the relative return sign. Stationarity of the internal coordinate means $b=\sigma cv$. Put $q=-\sigma c$. Eliminating v with $dv=cy-a$ gives

$$
(1+cq)y=(c+q)a.
$$

For either connection and every common drive a there exists a stationary internal load, generally different for the two connections. For $\sigma=+1$ the result is $y=0$. For $\sigma=-1$ it is $25y=-24a$. These are amplitude equations, also valid at zero drive.

Starting with $b_0=0$ gives the same first reading $y_0=ca$ in both cases. If the external drive is supplied anew each cycle, both external outputs are removed and only the returning internal coordinate is reused, then

$$
D(y_n)=(\sigma c^2)^n D(ca),\qquad
D(y)=(1-\sigma c^2)y-(c-\sigma c)a.
$$

The exact finite identity implies geometric decay of the defect in ordinary real analysis since $c^2=9/16$. The repeated drive and removal of outputs are boundary conditions. The identity gives no autonomous preparation of this drive.

## Transfer and the collinear addition law

The transfer equation reads $M_c(a,y)^T=d(v,b)^T$ with

$$
M_c=\begin{pmatrix}-1&c\\-c&1\end{pmatrix},\qquad
M_c^2=(1-c^2)I.
$$

For $|c|<1$, dividing by $\sqrt{1-c^2}$ gives a Lorentz reflection of determinant −1. An overall minus sign leaves that determinant unchanged. Reversing only the first output coordinate gives $B_c=\operatorname{diag}(-1,1)M_c$. With the same positive normalization this is a boost. Before normalization,

$$
B_r B_t=\begin{pmatrix}1+rt&-(r+t)\\-(r+t)&1+rt\end{pmatrix}.
$$

The projective parameter is therefore $(r+t)/(1+rt)$. For any finite oriented word start at $(D,N)=(1,0)$ and update to $(D+tN,N+tD)$. Each step multiplies $D^2-N^2$ by $1-t^2$, keeping the ratio defined for subunit parameters. This is the algebra of collinear velocity addition. A physical velocity interpretation would require an independently defined spacetime measurement.

The explicit Ω path realizes two contacts. The finite word calculation assumes oriented factors. It neither constructs arbitrary contact arrays on Ω nor identifies the coordinate change in the transfer equation with a dynamically required reflection on the return path. Deriving that identification would require a rule for coupling the signed ports beyond the pairing and shift used here.
