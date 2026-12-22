# Die Parität auf der Ω-Bahn und die Taktung des Registerbetriebs

Autor ChatGPT. Die Module `SyncOmega.lean` und `SyncRegister.lean` liegen unter `CNNA.PaperEPrototype` in den gleichnamigen Namensräumen. Das erste Modul importiert `ParityHit`, das zweite `SyncOmega`. Zeitkomponenten aus `RelativeClock` werden gesondert in `NullPair.md` behandelt.

## 1. Welcher Schritt und welcher Zustand?

Der Bezugspunkt $p$ ist ein beliebiger `OmegaNode TreeN.zero`. Alle Vektoren liegen in der ursprünglichen `OmegaHaarNamedEnergyCompletion p`. Wir verwenden deren reelle Paarung $B$ und $E(x)=B(x,x)$ über `TreeR QStar`. Die diskreten Indizes liegen in `TreeN`. Die hier bewiesene Geometrie bezieht sich auf den konkreten binären Standort $g=$ `PortBridge.apparatus` mit $g.\text{out}=0$, $g.\text{inlet}=1$ und Fremdschnittparameter $f=1$.

Die beiden Projektionen $P,Q$ sind `omegaHaarCompletion_reminimize` für die Schnitte `ffBufferRead g.node g.arity g.out` und `ffRecordForeign g TreeN.one`. Auf demselben Raum wirkt

$$
U=(2P-I)(2Q-I)=\texttt{omegaHaarCompletion\_responseStep}.
$$

Auf der schon vorhandenen Portebene $C(a,b)=\texttt{port}\ p\ a\ b$ ist $U$ der Rotor aus `RegisterExistingComplex.port_native_rotor`. Dort erfüllt der ursprüngliche normierte Kommutator $J$ die Identität $J^2=-I$ gemäß `port_native_J_square`. Für die Parität wählen wir die konkrete vorhandene Haar-Mode

$$
h=\texttt{ffBufferMode}\ p\ (\text{Wurzel des P-Schnitts})\ 0\ (\texttt{ffBufferWord}\ 0\ g.\text{inlet}\ 0).
$$

Die Wahl nutzt den Geschwisterkegel des $Q$-Schnitts. Der Schritt $U$ bleibt unverändert. `marker_unit`, `marker_fixed`, `marker_dark`, `orthogonal`, `eigen` und `marker_J_zero` zeigen

$$
B(h,h)=1,\quad Ph=h,\quad Qh=0,\quad B(h,C(a,b))=0,
\qquad Uh=-h,\quad Jh=0.
$$

Die Orthogonalität zur axialen Mode folgt aus dem unterschiedlichen Haar-Wort. Für die transversale Mode nutzt der Beweis `port_native_transverse` und die Selbstadjungiertheit von $P$. Der hier verwendete spektrale Operator $J$ vernichtet $h$. Seine komplexe Struktur auf der Portebene wird durch diese Rechnung nicht auf die Paritätsmode ausgedehnt. Ein Satz über sämtliche globalen komplexen Strukturen ist damit nicht verbunden.

## 2. Die gemeinsame Bahn

Schreibe $b(x)=B(h,x)$ und $Lx=x-b(x)h$. `signed_step`, `signed_iterate`, `strip_add`, `strip_scale`, `strip_step` und `strip_iterate` ergeben für beliebige $x$

$$
b(U^k x)=(-1)^k b(x),\qquad LU^k=U^kL.
$$

$L$ ist linear. Die exakte Entfernung der Zeigerkomponente ist ein Auswertungsfunktional. Für die Präparation $X_0=C(a,b_0)+\rho h$ mit beliebigen reellen $a,b_0,\rho$ ergeben `strip_scaled`, `signed_scaled` und `scaled_energy`

$$
LX_k=U^kC(a,b_0),\qquad b(X_k)=(-1)^k\rho,\qquad
E(X_k)=a^2+b_0^2+\rho^2.
$$

Für $\rho=1$ liefert `split_run` unmittelbar die Vektorgleichung $X_k=U^k C(a,b_0)+(-1)^k h$. Der Prototyp verwendet diese Einheitsamplitude. `read_eq` prüft die frühere Portenergie nach $L$ für $C(1,0)$. Bei der Bilanz muss die Anregung des Zeigers berücksichtigt werden. Da $Ph=h$ gilt, enthält die rohe Energie im $P$-Schnitt auch das Gewicht des Zeigers.

Für $x_k=U^kx$ und beliebigen Startindex $m$ gilt nach `timing_general`

$$
\frac{b(x_m)^2-b(x_m)b(x_{m+n})}{4}
=b(x)^2\,\pi(n),
\qquad \pi(n)=\frac{1-(-1)^n}{4}.
$$

Bei $\rho\ne0$ bestimmt diese Relation $\pi(n)$ eindeutig, unabhängig von Betrag und Vorzeichen der Anregung. `timing_scaled_iff` formuliert die Eindeutigkeit ohne Division. Die Inversion für einen beliebigen reellen Eingang ist damit nicht als allgemeines ausführbares Verfahren konstruiert. Für $\rho=1$ geben `sign_phase` und `timing_run` die exakte Übereinstimmung mit dem Wert von `ParityHit.phase`. Die Übereinstimmung betrifft den Vergleichswert des früheren elastischen Modells. Die beiden elastischen Stoßzustände werden hier nicht als mechanische Körper realisiert. Erforderlich sind die Ablesbarkeit der Mode und der Zugriff auf eine Referenz bzw. auf zwei Endpunkte.

Die Paritätsmode wird als Teil der Anfangspräparation gewählt. `empty_stays_empty` und `pure_empty` zeigen, dass der unbelegte Anteil bei beliebiger Iterationszahl exakt null bleibt. Der reine Rotor erzeugt diese Anregung nicht. Für $\rho=0$ reduziert sich die allgemeine Vergleichsgleichung auf $0=0$.

## 3. Kontrolle am vollständigen geschützten Registeroperator

Das Modul `SyncRegister` prüft zusätzlich die Operatoren aus `PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean`. Sei $W$ der Schreiboperator `ffDRPWriteRegisters`, $M$ der Schritt `ffDRPRecordAdvance` einschließlich des lateralen Transports und $R$ eine `ffDRPProtectedRound`. Laut Originaldefinition ist $R=M^2W$. Die Registerprojektionen heißen $P_i$, $i\in\{A,B\}$.

Die Mode $h$ wird auf das Wort $[g.\text{inlet},g.\text{out}]$ am gemeinsamen Ausgangspunkt umgeankert. Damit ist sie orthogonal zu sämtlichen Moden der Ausgangsbank. Der Eingangsarm sowie beide Registerarme liegen in disjunkten Kegeln. Die lateralen Grenzoperatoren lassen sie daher unverändert. Beide Schreibvertauschungen haben verschwindende Paarung mit $h$.

Aus `advance_scaled`, `advance_flip`, `writer_fixed`, `writer_read`, `protected_fixed` und `protected_invariant` folgt für jedes $x$ und jeden Skalar $\rho$

$$
W(\rho h)=\rho h,\quad M(\rho h)=-\rho h,\quad
b(Wx)=b(x),\quad b(Mx)=-b(x),\quad b(R^n x)=b(x).
$$

`register_dark`, `register_identical` und `unmarked_source` ergeben sogar für alle Rundenzahlen und beide vollständigen Registervektoren

$$
P_i R^n(x+\rho h)=P_i R^n x,\qquad
b(R^n\,\texttt{ffDRPSourceOnly}(a,b_0))=0.
$$

Damit sind drei Aussagen getrennt. Erstens liefert die vorbereitete Portbahn eine interne Parität für den Zählervergleich. Zweitens kehrt sich der Zeiger in jedem einzelnen Transport- und Antwortschritt $M$ um. Drittens sieht eine Abtastung ausschließlich nach ganzen geschützten Runden stets denselben Zeigerwert. Auch beliebig viele vollständige Registerablesungen bestimmen die hinzugefügte Amplitude nicht. Für eine autonome Kopplung muss eine physische Ablesung an den passenden Teilschritten oder eine andere nachgewiesene Taktquelle konstruiert werden. Insbesondere begründet die Rechnung keine Gleichsetzung einer Portiteration mit einer vollständigen Messrunde, einer externen Zeitdauer oder einer Triggerzeit.
