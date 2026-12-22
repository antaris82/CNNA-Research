# Paper E · Welche Information des Born-Rests erreicht den Port?

## Gegenstand und Voraussetzungen

Die Aussagen gelten für jeden zulässigen Anker `p : OmegaNode TreeN.zero` und die reelle Haar-Energievervollständigung `OmegaHaarNamedEnergyCompletion p`. Es gelten das native Skalarprodukt $g$ und $E(x)=g(x,x)$. Für die folgenden Formeln steht $j$ für die Verfeinerungsstufe, $m_j=j+2$ für `r248Arity j`, $n_j$ für die zusätzliche Fensterlänge und $k$ für die spätere Taktzahl des Ports. Diese Indizes haben verschiedene Bedeutungen. Die Verfeinerung ist keine Folge von Einzeldetektionen.

Der Anfangszustand $X$ ist `PaperEActual.source p`, also `SixArm.prepare` am festen Standort `SixArm.six` mit Bankkoordinaten $(1,0)$. Die Bereitschaft und die leere Anfangsaufzeichnung stehen in `PaperEActual.quarter`. Der Rotor ist `JointStep.rotor j`. Für $d=0,1$ stehen die Lean-Werte `false` und `true`. Die beiden Richtungen des Born-Effekts und die späteren beiden Portkoordinaten sind zunächst verschiedene Größen.

Bei $L_j=m_j+n_j$ sei $T_j$ der tatsächliche $L_j$-Schritt von `SixArm.path`, $Q_{j,d}$ die endliche Auswahl der gespeicherten Komponenten durch `BornEffect.slots`. Die von `BornEffect.effect` berechneten Vektoren sind

$$
Y_{j,d}=T_j^{-1} Q_{j,d} T_j X.
$$

`BornEffect.pull`, `path_pull`, `path_pair`, `self`, `idem`, `orthogonal` und `energy` liefern die Rückführung, die Projektoreigenschaften, $g(Y_{j,0},Y_{j,1})=0$ und $E(Y_{j,d})=\mathrm{score}_{j,d}$. Das Rückführen ist eine mathematische Operation am dynamischen Modell. Seine technische Realisierung in einer vorwärts laufenden Anordnung bleibt zu zeigen.

## Endliche Eingangsgrößen

$P_j$ steht für `BornApprox.restrictInput` mit Tiefe $m_j$. Dieser Operator behält die Bank und das erste Eingangspräfix. Mit `BornBoth.residual` werden

$$
u_j=(I-P_j)Y_{j,0},\qquad v_j=(I-P_j)Y_{j,1}
$$

gebildet. Beide Vektoren sind bereits für endliches $n_j$ definiert. `BornProbe.lean` verwendet dieselbe Referenz für beide Messrichtungen. In der einfachsten gleich langen Kalibrierung ist sie $R_j=u_j$. Das ist eine gewählte Orientierung am ersten Effekt. Es wird keine vom Präparationszustand unabhängige Referenzquelle hergeleitet.

Die Polarisierung ist

$$
\pi(r,x)=\frac{E(r+x)-E(r)-E(x)}2=g(r,x).
$$

`polar_eq` beweist diese Gleichheit. Es folgt $(\pi(R_j,u_j),\pi(R_j,v_j))=(E(u_j),g(u_j,v_j))$. Der zweite Eintrag enthält die vorzeichenabhängige Information. Aus den beiden Restnormen allein lässt er sich im Allgemeinen nicht rekonstruieren.

`ProbeCut.lean` beweist in `Cut.split` die exakte Aufteilung des Skalarprodukts aus der orthogonalen Bilanz auch für $x+y$. Für die tatsächlichen Effektbilder folgt in `Cut.exact_input` für jedes $j$ und jedes Fenster

$$
\boxed{
  \pi(R_j,u_j)=\mathrm{score}_{j,0}-E(P_jY_{j,0}),\qquad
  \pi(R_j,v_j)=-g(P_jY_{j,0},P_jY_{j,1}).
}
$$

Die Paarungen im Rest und im behaltenen Teil heben sich also exakt auf. Die Identität allein erzwingt kein Vorzeichen. Sie liefert eine alternative Rechnung mit Ausgangssumme und den beiden behaltenen Effektbildern. Nur das Präfix von $X$ oder nur die zwei Ausgangssummen genügen hierfür nicht als Beweisgrundlage. `PaperEPrototype.retained` im Modul `Preload.lean` verwendet diese Gleichheiten bei der einmaligen Vorladung mit dem gewählten Verstärkungsfaktor vier.

## Fensterabhängigkeit und kontrollierte Approximation

`ProbeWindow.lean` berechnet die Paarung direkt am endlichen Modell. `Window.individual` und `Window.combined` identifizieren die Normen der beiden Reste und ihrer Summe mit den entsprechenden Eingangsabschnitten zwischen $m_j$ und $L_j$. `Window.finite_pair` überträgt damit die gemischte Paarung auf die im Born-Beweis behandelten Fensterkoordinaten. Die Vektoren im ursprünglichen Raum und ihre auf den Anfang verschobenen Fensterdarstellungen werden dabei nicht gleichgesetzt.

Setze $s_j=\mathrm{nativeOutletSurvival}(j)=\mathrm{cl104A}(j)^2$ und $a_j=1-s_j^{n_j}$. Aus `BornEscape.deep_limit`, `BornBoth.cross_limit`, der tatsächlichen Einheitsbank und `EarlyInlet.fast_gain` folgt in `Window.gain_limit` für jede Folge mit $a_j\to a$

$$
 (\pi(R_j,u_j),\pi(R_j,v_j))
 \longrightarrow
 \left(\frac a2-\frac{a^2}4,-\frac{a^2}4\right).
$$

Die Summe der beiden Grenzwerte ist damit $a(1-a)/2$. Für $0<a<1$ bleibt eine Abweichung von der idealen Gegenorientierung. Diese letzte Vereinfachung ist elementare Algebra. Für eine separat vorgegebene konvergente skalierte Fensterzeit $n_j/m_j^2\to\tau$ liefert der bestehende Satz `NativeEuler.scaled_exists` den einsetzbaren Wert $a=1-y$ mit `ExpNeg` für $y=\exp(-16\tau)$. Das ist die Zeit der Born-Fensterskalierung. Eine Gleichsetzung mit den beiden Zeitkomponenten der späteren Zählerdynamik folgt daraus nicht.

| Fenster | Lean-Satz | Unverstärkte Grenzwerte |
| --- | --- | --- |
| $n_j=m_j$ | `Window.short` | $(0,0)$ |
| Für jedes $h$ schließlich $n_j\ge 2^h m_j^2$ | `Window.long` | $(1/4,-1/4)$ |
| $n_j=m_j^3$ | `Window.cubic` | $(1/4,-1/4)$ |

Das kubische Protokoll ist explizit und benötigt keine Existenzwahl. Die Grenzwerte geben keine exakte Gleichheit bei jeder endlichen Stufe.

Eine zweite Herleitung in `BornProbe.lean` und `ProbeFinite.lean` bindet das Resultat an die terminalen Bilder $Y^\infty_{j,d}$ gemäß `BornTerminal.Graph`. Mit `BornStrong.diagonal` und der Kontraktivität der Restbildung gibt `uniform_schedule` eine lange Schwellenfolge $N$, so dass für jedes punktweise längere Zusatzfenster $n\ge N$, beide Richtungen und alle zugehörigen Graphen

$$
 E\big((I-P_j)Y_{j,d}-(I-P_j)Y^\infty_{j,d}\big)\le 2^{-j}.
$$

Diese Energieabschätzung heißt `Adequate`. Die Normschranke ist ihre Quadratwurzel. Sie wird für die so gewonnenen Fenster beansprucht. Aus `Window.cubic` allein folgt diese Fehlerordnung für das kubische Protokoll nicht. Mit Cauchy-Schwarz erhält `calibrated` die beiden Paarungsgrenzwerte gegen terminale Reste und `finite_signals` dieselben Werte auch bei getrennt gewählten adäquaten Fenstern für Kalibrierung und Signal. `finite_launch` ist die gemeinsame Existenzfassung.

## Weshalb bloße Beimischung in CL-300 nicht genügt

`ProbeDark.lean` definiert `Dark.Weak` über sämtliche festen Testvektoren. `Dark.terminal_weak` verwendet `BornWeak.invisible`. `Window.weak_any` beweist zusätzlich direkt für **alle** endlichen Fensterfolgen und jeden festen Vektor $r$

$$
 g(r,u_j)\to0,\qquad g(r,v_j)\to0.
$$

Dazu rekonstruiert `StreamSynthesis` denjenigen Teil von $r$, der dieselbe Bank und denselben Eingang besitzt. `BornTerminal.ignore` erlaubt seinen Einsatz in der endlichen Paarung. Die Präfixe konvergieren stark gegen diesen Teil und die Projektorbilder bleiben durch $E(X)$ beschränkt. Der Schluss gilt für jeden festen Testvektor einzeln. Eine uniforme Aussage über mitwandernde Testvektoren wäre durch `Window.cubic` widerlegt.

Für den geschützten CL-300-Operator $W_t$ nach $t$ Runden bezeichne $C_t(x)$ die Differenz der beiden Registerenergien. `PaperEHidden.mixed` ist der Mischterm $C_t(x+y)-C_t(x)-C_t(y)$. `Dark.fixed_setup` zieht den Testvektor mit `ff_drp_protected_rounds_native_adjoint` zurück und zeigt das Verschwinden dieses Mischterms für festes $x$, festen Ort und Port sowie festen Horizont, wenn $y$ schwach gegen null geht.

Für einen festen Standort $g$ mit `g.arity = 0` und einen zulässigen festen Port $f$ sei $S(a,b)=\mathrm{ffDRPSourceOnly}(p,g,f,a,b)$. `Dark.axes` verwendet `ff_drp_pullback_recovers_source_axes`. Mit dem Vorfaktor zwei aus `PaperEHidden.cross_formula` wird der Mischterm für jeden Horizont $4+t$ exakt zu

$$
 2\big(a\,g_p(S(1,0),y)-b\,g_p(S(0,1),y)\big).
$$

Daher darf in `Dark.moving_setup` sogar der Speicherhorizont beliebig wechseln, ebenso dürfen $a_j,b_j$ beliebig variieren, sofern $a_j^2,b_j^2\le K$ für ein gemeinsames festes $K$. Der Mischterm jedes Arms verschwindet einzeln. `Window.no_mixed` belegt dies für `PortBridge.apparatus`, Port eins und `PaperEHidden.base` bei beliebigen Fenstern. Das Ergebnis betrifft den Mischterm. Es beweist weder das Verschwinden aller Registerenergien noch die Unmöglichkeit anderer Kopplungen. Der Übergang zur bewegten Polarisation ist deshalb ein expliziter zusätzlicher Modellschritt.

## Orientierung am vorhandenen komplexen Port

`Orientation.lean` arbeitet im Namensraum `CNNA.PaperEPrototype.Orientation`. Die Portebene stammt aus `PaperETemporal.port`. Auf dieser Ebene gilt für das bestehende `omegaHaarSpectralComplex` aufgrund von `omegaHaarSpectralPlane_complex`, dem Winkelmodus und `RegisterExistingComplex.port_normalizer`

$$
 J\,\mathrm{port}(x,y)=\mathrm{port}(-y,x).
$$

`port_action`, `commutes` und `native` identifizieren für alle $k$ die freie native Antwort des Ports auf $q_+=(1,1)$ mit der durch $J$ transformierten Antwort auf $q_-=(1,-1)$. Der Satz über das Kommutieren ist auf diese Portebene beschränkt.

`same_input` zeigt gleiche Anfangsnorm und gleiche Einzahlungen beider Kanäle bei $k=0$. `swapped` und `exchanged` ergeben bei festgehaltenen Messachsen für alle $i,k,N$

$$
 d_i(k,q_+)=d_{1-i}(k,q_-),\qquad
 \mathrm{acc}_i(N,q_+)=\mathrm{acc}_{1-i}(N,q_-).
$$

Nach `later` weichen die Einzahlungen des ersten Kanals für **jeden** positiven Takt voneinander ab. Der Beweis greift auf `ElasticPort.unbalanced` zurück. `second` zeigt den Unterschied der kumulierten Einzahlungen des ersten Kanals nach zwei Takten. Die Gegenprobe variiert die Orientierung der Portvorladung und fixiert die Geräteachsen. Sie behauptet keine zweite Born-Präparation mit denselben Randbedingungen.

**Interpretationsgrenze.** Auf einer isolierten komplexen Geraden sind $q_+$ und $q_-$ durch Multiplikation mit $i$ verbunden. Eine nur vom komplexen Strahl abhängige Messgröße müsste ihnen denselben Wert zuordnen. Die einzelnen reellen Achsenquadrate verwenden dagegen eine feste Phasenreferenz. Ihre Einbettung als relative Messung in einen gemeinsamen Zustand von Quelle, Referenz und Apparat ist eine ausstehende physikalische Beweispflicht. Auch der Nachweis einer autonomen, kausalen und normverträglichen Realisierung der Polarisation und Vorladung folgt aus den obigen Identitäten allein nicht.

## Prüfumfang

Die sechs Module `BornProbe`, `ProbeFinite`, `ProbeCut`, `ProbeDark`, `ProbeWindow` und `Orientation` wurden mit Lean 4.35.0 unter `-DwarningAsError=true` übersetzt. `leanchecker --verbose` spielte alle sechs Module erfolgreich nach. Die Axiomabfrage aller 52 darin explizit deklarierten Definitionen und Sätze ergab 47-mal `propext` und `Quot.sound` und fünfmal ausschließlich `Quot.sound`. Dies ist eine technische Eigenprüfung. Der Abhängigkeitsbaum ergänzt die bisherigen Studien um `Phase3_0193.GenesisDRPRecordPullback` sowie die Paper-H-Module `TargetInlet`, `BornDistance`, `BornConclusion`, `BornRefinement`, `BornClock` und `BornWeak`, soweit sie in der vorhandenen Umgebung fehlen.
