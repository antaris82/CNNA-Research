# Paper E/F · Kann eine Response ihren nächsten Kontakt selbst verändern?

**18. Dezember 2026. Offene Beweispflichten CL-150 bis CL-154.** Dieser Abschnitt ergänzt die [Untersuchung von Phase, Dauer und konkurrierenden Ausgängen](../DURATION.md). Er behandelt eine Frage, die dort offenblieb. Wie unterscheiden wir den Einfluss eines gespeicherten Zustands auf die nächste Energieübertragung von einer Änderung der überhaupt möglichen Kopplungen?

Für die betrachteten Ω-Reflexionen entsteht bereits bei festem Ablauf eine messbare Änderung der übertragenen Energie. Bei einem bestimmten Wort kann eine exakte Auslöschung nur einen Kontakt anhalten. Die Menge aller durch freie Fortsetzung erreichbaren Zustände bleibt erhalten. Eine stärkere Aussage betrifft jede Abbildung auf dem ganzen Haar-Raum, die alle Paarungen erhält und pro Zustand eine der beiden Geschwisterreflexionen realisiert. Sie muss mit einer der beiden Reflexionen auf dem **gesamten** Raum übereinstimmen. Eine echte Wahl des Zweigs bräuchte also eine andere mathematische Realisierung.

[Weiterführende Untersuchung CL-155 bis CL-158](../moving/README.md) mit der tatsächlichen zeitlichen Ablesefamilie und Kopplungskovarianz.

## CL-150 · Beitrag der beiden Vorlagen von Dot

[SwitchPhaseDraft.lean](SwitchPhaseDraft.lean) und [SwitchBlockDraft.lean](SwitchBlockDraft.lean) sind unveränderte native Quellen aus den beiden Nachträgen. Die in beiden Paketen enthaltene erste Datei war bytegleich. Die drei tatsächlichen Projektionen auf dem benannten Ω-Haar-Raum seien $Q$ (Basis), $A$ und $B$ (zwei verschiedene Geschwister). Das Repository verwendet $R_C=2C-I$. Wir schreiben

$$
v=e_i-e_j,\quad w=e_i+e_j,\quad s=(A+B)v,\quad d=(A-B)v,\qquad
\lambda=P^{-2},\quad \mu=(P-2)/P^3 .
$$

Die Kompression auf den Basisschnitt liefert $QAv=\lambda e_i$, $QBv=-\lambda e_j$, $QAw=\mu e_i$ und $QBw=\mu e_j$. Die Orthogonalität der Geschwisterprojektionen ergibt $R_As=d$. Weiter ist $d$ orthogonal zu $v,s$, $E(d)=\lambda E(v)$ und $\mu d=\lambda(A+B)w$. Bei $P>2$ kann ein einzelner Kontakt daher eine geeignete Präparation aus der Kontrastebene vollständig in die gemeinsame Ebene übertragen. Die Trennung beider Ebenen unter dem vollständigen CL-107-Wort bleibt damit vereinbar. Für $P=2$ entfällt die Interpretation als nichtentartete gemeinsame Ebene.

Der Raum $K=\operatorname{span}(e_i,e_j,Av,Bv)$ ist unter jedem endlichen Wort in den drei Reflexionen invariant. Er ist der kleinste solche lineare Raum, der $v$ enthält. Linearer Abschluss erlaubt Summen und Skalierungen. Die tatsächlich erreichbaren Einzelzustände müssen diesen Raum nicht ausfüllen. Die vier Paarungen mit seinen Erzeugern bestimmen ihre eigene Zukunft für jede gemeinsam vorgegebene Folge. Bei $P\ge4$ kann die Reflexion an einem dritten Geschwister den Block verlassen (`ff_switch_block_third_cut_breaks`). Das beweist die Wirkung eines zusätzlich zugelassenen Kontakts. Die Erzeugung dieses Kontakts durch die bisherige Response bleibt offen.

### Korrektur zur Dimensionsrechnung in der Begleitnotiz

Für die dort genannte Basis ist mit $r=-1/(P-1)$, $G=\left(\begin{smallmatrix}1&r\\r&1\end{smallmatrix}\right)$, $J=\operatorname{diag}(1,-1)$ und $g=\lambda P/(P-1)$ die Gram-Matrix

$$
\begin{pmatrix}G&\lambda GJ\\ \lambda JG&g I\end{pmatrix}.
$$

Nach Elimination des sichtbaren Blocks ist das Schur-Komplement $gI-\lambda^2 JGJ$. Seine Eigenwerte sind $g(1-\lambda)$ und $g(1-\mu)$. Die in der Vorlage genannten Faktoren $\lambda(1-\lambda)$ und $\mu(1-\mu)$ gehören nicht zu diesem Schur-Komplement in diesen Koordinaten. Für $P>2$ bleiben alle benötigten Eigenwerte positiv. Die Dimension vier ist eine algebraische Folgerung in Prosa, zusätzlich mit 78 Aritäten geprüft. Die Lean-Beweise verwenden nur vier Erzeuger.

## CL-151 · Die Übertragung kehrt auf derselben Bahn zurück

[NativePhaseTransferDraft.lean](NativePhaseTransferDraft.lean) verallgemeinert die Energiebilanz auf $y=av+b(s-\lambda v)$. Die nach dem Kontakt $R_A$ außerhalb der Kontrastebene befindliche Energie ist

$$
E_{\rm außen}=\lambda\left(a+(1-\lambda)b\right)^2 E(v).
$$

Die [Herleitung mit Pythagoras](PHASE_TRANSFER.md) enthält den vollständigen Zerlegungssatz. Insbesondere ergibt sich aus dem Wort $W=R_QR_A$ ohne Schwelle und ohne Abfrage des Zustands

$$
E(y)>0,\quad E_{\rm außen}(R_A y)=0
\quad\Longrightarrow\quad
E_{\rm außen}(R_A W y)=4\lambda(1-\lambda) E(y)>0 .
$$

Hier bezeichnet $E_{\rm außen}(z)$ die Energie des zu $\operatorname{span}(v,s)$ orthogonalen Anteils von $z$. Die erste Voraussetzung an die Richtung des Eingangs ist wesentlich. Auf der transferfreien Geraden ist $y=b(s-v)$. Der erste Kontakt kehrt sein Vorzeichen um, die Basisreflexion dreht die zweite Quadratur um. Beim nächsten Kontakt an derselben Stelle ist der Übertragungsanteil dadurch festgelegt. Für $P=3$ ist er $32/81$, für $P=4$ ist er $15/64$. Wiederholt man ausschließlich $R_A$, bleibt diese Gerade dagegen erhalten. Die Wahl der Folge hat somit physikalisch relevante Konsequenzen, sofern die Kontakte diese Reflexionen realisieren.

## CL-152 · Mögliche Fortsetzungen

[NativeFutureOrbitDraft.lean](NativeFutureOrbitDraft.lean) beweist für jede endliche Vorgeschichte über einer festen Schnittmenge, dass die Menge aller durch beliebige spätere Wörter erreichbaren Zustände gleich bleibt. Das Rückwort kann jede frühere Folge aufheben. Das gilt auch bei zustandsabhängiger Wahl der bisherigen Schritte, sofern anschließend alle Fortsetzungen erlaubt sind. Diese Voraussetzung darf man bei einem fest ablaufenden Detektor nicht stillschweigend annehmen.

Die [Rekonstruktion aus vier Kontrasttests](FUTURE.md) verwendet das leere Wort, $A$, $B$ und erst $Q$, dann $A$. Im Block können diese vier alternativen Tests gemeinsam nur den Nullzustand übersehen. Die benötigte Tiefe von zwei Reflexionen ist bei $P=3$ scharf. Das ist eine Aussage über alternative Fortsetzungen desselben Zustands. Sie liefert keine Wartezeitgarantie für eine bestimmte Bahn.

## CL-153 · Feste Dynamik und mögliche Rückwirkung

[NativeFiniteEchoDraft.lean](NativeFiniteEchoDraft.lean) benutzt `CL21Span` und `cl21_ordered_invariant` aus [CL-21](../../../../../PHASE_III/Phase3_0117/FiniteResponseWordSpan.lean). Der zentrale Schritt `rank_step` erfordert für die Abbildung $T$ nur die Erhaltung aller Paarungen. Liegen $x,Tx,\dots,T^d x$ nach Multiplikation mit demselben von null verschiedenen Skalar in einem von $d$ Vektoren erzeugten Raum, dann gilt für jeden festen Testvektor $f$

$$
\langle f,T^j x\rangle=0\quad(1\le j\le d)
\quad\Longrightarrow\quad \langle f,x\rangle=0.
$$

Anschaulich hätte bei nichtverschwindendem Anfangswert die Matrix $\langle T^i f,T^j x\rangle$ eine nichtverschwindende Diagonale und darüber nur Nullen. Das ist bei $d+1$ Spalten in einem Raum mit $d$ Erzeugern unmöglich. Lean beweist dies ohne Determinante und ohne eine Entscheidung über reelle Gleichheit. Für jeden denkbaren Erzeuger $e$ mit $\langle f,e\rangle\ne0$ reduziert

$$
y\longmapsto \langle f,e\rangle y-\langle f,y\rangle e
$$

die Zahl der Erzeuger um eins. Auf den stillen Spalten wirkt diese Abbildung als gemeinsame Skalierung. Die Induktion setzt beim Test $Tf$ und Zustand $Tx$ fort. Die Stabilität reeller Gleichheit unter doppelter Negation erlaubt den Schluss für alle Erzeuger. Es wird kein Inverses aus bloßer Ungleichheit konstruiert.

Für ein fest wiederholtes Wort im Viererblock schließen vier nachfolgende Nullen einen unmittelbar vorher sichtbaren Wert aus (`four_steps`). Der Satz hat eine andere Reichweite als der scharfe Drei-Nullen-Zeuge für das spezielle [CL-107-Wort](../PHASE_SHARP.md). Allgemeiner ergänzen wir die native Kommutatorliste von CL-21 um den Anfangszustand. Der geordnete Abschluss liefert für eine Liste von $k$ erlaubten Schnitten die obere Erzeugerzahl

$$
D(k)=2^k\left(1+k(k-1)\right).
$$

Wiederholungen in der Liste sind erlaubt. Die Schranke beansprucht keine Optimalität. Bei $k=3$ liefert sie 56, wenn der Anfangszustand im gesamten Raum frei bleibt. Im obigen Block genügen vier. Für jedes fest wiederholte Wort aus der Liste erzwingt ein späteres Fenster von $D(k)$ exakten Nullen bereits die anfängliche Null (`late_silence`). Dieselbe Aussage für die Differenz aufeinanderfolgender Ablesungen (`late_plateau`) verhindert den Übergang eines zunächst veränderlichen linearen Werts in ein dauerhaft exaktes Plateau. Die Ablesung erfolgt jeweils in derselben Phase des wiederholten Wortes.

### Können die Kontakte selbst vom Zustand abhängen?

`autonomous_silence` erlaubt eine einzige Aktualisierung $T$, die für jedes $x$ durch ein eigenes endliches Wort über der festen Liste realisiert wird. Erhält dieses $T$ für alle $x,y$ die Paarung $\langle Tx,Ty\rangle=\langle x,y\rangle$, bleibt die Fenstergrenze bestehen. Die Voraussetzung ist stärker als die bloße Erhaltung der Energie jedes Zustands.

Für zwei mögliche Kontakte $R_A,R_B$ liefert `sibling_rigidity` die stärkere Alternative

$$
\left(\forall x,\ Tx=R_A x\ \lor\ Tx=R_B x\right)
\quad\Longrightarrow\quad T=R_A\ \lor\ T=R_B
$$

unter derselben Paarungsvoraussetzung. Der Beweis leitet die Additivität von $T$ her. Vergleicht man $x,y,x+y$, so muss es für jedes Paar eine gemeinsame Wahl geben. Auf $u=Av$ wirken beide Reflexionen verschieden, denn $R_Au=u$, $R_Bu=-u$ und $Qu=\lambda e_i\ne0$. Die Wahl für $u$ legt die Abbildung auf allen anderen Zuständen fest. Die Bedingung, dass ein Verfahren überall eine der beiden Reflexionen ausführt, wird hier geprüft, nicht als physikalischer Mechanismus eingeführt.

Eine Kontrolle zeigt die Grenze. Bei den zwei Eingängen $u,2u$ erhalten die Ausgaben $u,-2u$ beide Einzelenergien und kehren die gegenseitige Paarung um. Der Satz verbietet keine allgemeinere Wechselwirkung auf einem vergrößerten Raum, keine regionale Reduktion und keine Dynamik, in der nur die Norm jedes einzelnen Eingangs erhalten bleibt.

### Quantitative Ergänzung in Prosa

Für dieselbe Paarungserhaltung und eine in einem Raum mit $d\ge1$ Erzeugern eingeschlossene Bahn sei $b_n=\langle f,T^n x\rangle$, $M=\|f\|\|x\|$ und $b_0\ne0$. In der üblichen reellen Auswertung gilt für jeden ganzzahligen Abstand $s\ge1$

$$
\max_{1\le j\le d}|b_{js}|\ \ge\
\frac{|b_0|^{d+1}}{((d+1)!-1)M^d}.
$$

Die Matrix mit Einträgen $\langle T^{is}f,T^{js}x\rangle$ für $0\le i,j\le d$ hat Determinante null. In der Entwicklung liefert die Identität $b_0^{d+1}$. Jede andere Permutation benutzt mindestens einen Eintrag oberhalb der Diagonalen. Alle übrigen Faktoren sind nach Cauchy-Schwarz durch $M$ beschränkt. Das ergibt die Formel. Sie schließt ein Abklingen auf exakt null im Grenzwert für eine anfangs sichtbare lineare Ablesung aus. Die untere Schranke kann weit unter einer physikalischen Schwelle liegen. Diese Determinantenrechnung ist eine mathematische Ergänzung außerhalb des Lean-Beweises.

## CL-154 · Warum die offene CL-104-Bahn grundsätzlich weiter geht

[NativeOutletSeparationDraft.lean](NativeOutletSeparationDraft.lean) prüft nun sogar frei wechselnde Folgen. Es gibt hier keine Voraussetzung, dass der Wechsel insgesamt die Paarung bewahrt. Für den wirklichen [CL-104-Schritt](../../../../../PHASE_III/Phase3_0212/CL104Outlet.lean) $F$, seinen normierten Speicher $u$ und $a^2+\beta^2=1$ benutzen wir den nativen Satz $\langle u,F^n u\rangle=a^n$. Der Testvektor $f=u-aFu$ liefert exakt

$$
\langle f,u\rangle=\beta^2>0,\qquad
\langle f,F^n u\rangle=a^n-a\,a^{n-1}=0\quad(n\ge1).
$$

Das widerspricht der obigen Fenstergrenze, sobald die ersten $d+1$ Zustände in einem von $d$ Vektoren erzeugten Raum lägen (`no_finite_bank_span`). Deshalb kann kein fester endlicher Vorrat an Schnitten die vollständige Bankbahn reproduzieren. Schon für die Zustände $0,\dots,D(k)$ ist das ausgeschlossen. Jeder Zeitpunkt darf sein eigenes Wort beliebiger Länge erhalten und sogar direkt vom Anfangszustand aus erreicht werden (`no_adaptive_outlet`). Es wird keine algorithmische Beschränkung der Wortwahl benutzt.

`no_decoded_history` erlaubt zudem einen frei gewählten Anfangszustand auf einem anderen benannten Haar-Raum sowie eine feste lineare Abbildung auf den Ausgangsraum. Die Bilder der Erzeuger erzeugen auch alle ausgelesenen Zustände. Die gleiche Grenze bleibt bestehen. Diese Aussage erfordert die vollständige CL-104-Zustandsfolge. Sie verbietet keine Nachbildung einzelner Randstatistiken, wechselnde Auslesungen, nichtlineare Abbildungen oder wachsende Schnittmengen. Der ältere Satz [CR19b74](../../../../../PHASE_III/Phase3_0212/CR19b74OutletNonfinite.lean) prüft die Gleichheit ganzer Operatoren mit endlichen Schnittausdrücken. Hier genügt die Geschichte eines einzigen Anfangszustands, selbst bei freier Wortwahl.

## Konsequenz für die Messfrage

Die Unterdrückung eines Energieanteils kann durch den Zustand selbst entstehen und auf derselben Bahn wieder verschwinden. Der geschlossene Viererblock erzwingt keine exklusive stabile Antwort. Die aus CL-104 bekannte offene Fortbewegung erzeugt dagegen immer weitere linear unterscheidbare Zustände. Das beweist noch keine Auswahl eines Arms. Ein künftiger Kopplungsnachweis muss zeigen, wie ein tatsächlich transportierter Anteil den späteren Zugriff auf einen konkurrierenden Kanal verändert. Die Erhaltung einer quadratischen Norm allein reicht für diese Schlussfolgerung nicht. Eine Born-Verteilung exklusiver Ereignisse wurde hier nicht abgeleitet.

## Reproduktion und Status

Die [sechs isolierten Entwürfe](replay/status.json) enthalten 87 Theoreme einschließlich privater Hilfssätze. Der native Abschluss umfasste 1.146 Quelldateien. Der gezielte Lauf verwendete vorhandene native Buildprodukte sowie neu gebaute Abhängigkeiten. Die [Axiomprüfung](replay/axioms.json) erfasste sämtliche 419 Deklarationen der sechs Module einschließlich privater und generierter Konstanten. Alle Axiommengen liegen innerhalb von `propext` und `Quot.sound`. Der externe Prüftreiber verwendet die Metaprogrammierschnittstelle von Lean. Die Entwürfe selbst importieren weder diese Schnittstelle noch Mathlib. Es gab keinen vollständigen Projektneubau.

Zum Wiederholen im Repository-Stamm mit Lean 4.35.0 die registrierten Voraussetzungen bei Bedarf mit dem gezielten Build erzeugen und den Replay in ein neues Verzeichnis schreiben.

```bash
d=knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/feedback
lake build +Phase3_0212.SiblingDarkGram +Phase3_0117.FiniteResponseWordSpan +Phase3_0212.CL104Outlet +Rootless_Global.G0j46RealZeroEnergyRigidity
lake env python3 -B "$d/replay/replay.py" "$(mktemp -d)/run"
```

Der [Replay](replay/replay.py) prüft zusätzlich die rationalen Kontrollen der beiden Vorlagen und [weitere Gegenproben](replay/feedback_controls.py) einschließlich 648 Wörtern, der Rückkehrformel, der scharfen ternären Tiefe und der Gram-Matrix von fünf Speicherzuständen. Diese Stichproben ergänzen die Beweise. Die Registrierung erfolgt im Entwurfszweig. Eine unabhängige Übernahme, Prüfung, Integration oder Freigabe für die Paper ist damit nicht erfolgt.
