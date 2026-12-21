# Welche Ω-Dynamik könnte Welle, Anregung und Feld gemeinsam tragen?

**CNNA · Forschungsbericht vom 21. Dezember 2026**

GitHub-Basis [4d5c3f68](https://github.com/antaris82/CNNA-Research/tree/4d5c3f68c912aa726094521cb64f10abf39e5e00) · Lean 4.35.0 · Arbeitsstand vor unabhängiger Prüfung

## Ergebnis und Reichweite

Der aussagekräftigste Gegenstand ist derzeit eine **Bahn von Zuständen auf Ω mit überprüfbaren Beziehungen zwischen regionalen Ablesungen**. Die gemeinsame Herleitung gelingt für einen fest gewählten Schritt auf einem konkreten zweidimensionalen Teilraum. Eine schwankende, phasenempfindliche Antwort, eine erhaltene innere Beziehung und die Wirkung auf eine regionale Algebra lassen sich an diesem einen Schritt nachweisen. Der Übergang in das hier untersuchte Register setzt zusätzlich eine Einspeisung voraus.

Die weitergehende Aussage über eine einzige fundamental ausgewählte Dynamik bleibt offen. Zwei Befunde begrenzen sie erheblich.

1. Bei der untersuchten freien Bewegung kann man aus zwei idealen Registerkontrasten alle späteren Kontraste bestimmen. Ein exakt dunkles Register ist pro nichttrivialer Bahn bei höchstens **einer** Einspeisezeit möglich. Der Zeitpunkt braucht gar nicht zu existieren. **Vorhersagbarkeit der beiden Gewichte und Entstehung eines einzigen Ereignisses sind verschiedene mathematische Fragen.**
2. Für den konkreten gewichteten Generator aus Paper H bleibt ein inneres Profil exakt erhalten, während es jeder hinreichend schmalen, auch mitbewegten Sicht entweicht. Die dazugehörige erhaltene Projektion ist durch die ursprüngliche Response-Algebra stark approximierbar. Der Abstand in Operatornorm zu dieser Algebra ist jedoch exakt $1/2$. Ein einzelnes festes Messgerät aus ihrem Normabschluss kann diese Information über beliebig lange Zeit nicht als unterscheidbaren konstanten Eintrag auslesen.

Die erste Aussage enthält neue Lean-Beweise. Die zweite ist eine bedingte analytische Ableitung in der gewöhnlichen reellen Hilbertraumrealisierung. Keine der beiden ist eine experimentelle Identifikation eines Teilchens.

## 1 · Prüfgrundlage und Zuordnung A–H

Der neu eingelesene Quellbaum hat die Git-Identität `9e2aec32ee38bf44310e24a1cee6d9371cc01fcb`. Für die lokale Wiederherstellung wurden zwei geprüfte Git-Bundles bis `3fd0fd0b` und die 31 geänderten GitHub-Dateien bis `4d5c3f68` verwendet. Alle 31 Blob-Identitäten wurden geprüft. Der resultierende Indexbaum stimmt mit dem Aktivierungsmanifest überein. Damit ist der Quellbaum identisch. Die drei jüngsten Git-Commit-Objekte wurden lokal nicht nachgebaut. Gegenüber dem [Ausgangsstand eba0a684](https://github.com/antaris82/CNNA-Research/compare/eba0a684241c3b9b893ac573d0c9f899f7995a0e...4d5c3f68c912aa726094521cb64f10abf39e5e00) betreffen die neun Änderungen nur den Workflow.

Die lokale Projektion des Katalogs zum historischen Stand `4d5c3f68` meldet null Konflikte. Unter den einschlägigen Einträgen sind CL-104, CL-109, der Folgeauftrag CR-claude-1aef und CL-217 geschlossen. CL-213 und CL-241 sind teilweise bearbeitet. CL-207 sowie CL-263 bis CL-267 sind offen. Status und mathematischer Umfang wurden getrennt geprüft. Der Befund zu CL-213 betrifft im Katalog insbesondere den Aritätsnachfolger und die Reihenfolge der Schritte. Die globale Wahl einer Theorie umfasst viel mehr.

| Teil der Reihe | Entscheidende Stelle im Code oder im Entwurf | Grenze für die gemeinsame Herleitung |
|---|---|---|
| A | [OmegaNode, Schritt, Elternbeziehung, Eingang](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean#L823) und [harmonische Profile](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/GlobalOmega/FreeResponse/Rootless_Global/G255NoteSectorProfiles.lean#L70) | Wurzellosigkeit lässt Achse, Orientierung, Adressierung und die Auswahl der Kinder bestehen. Physikalische Raumzeit ist damit offen. |
| B | [Rationaler Spurtest](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0212/C109Trace.lean#L122), [Nichtwiederkehr](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0212/CR1aefTrace.lean#L252) | Eindeutigkeit aus exakten Daten ist schwächer als ein Verfahren, das aus endlichen fehlerbehafteten Daten einen Treffer erkennt. |
| C | [Kommutant](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0100/GlobalCommutant.lean#L140), [binäre Rang-eins-Schale](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0104/BinaryAtoms.lean#L114) | Die Identifikation einer Drehung mit einer unbeobachtbaren Phase verändert die regionalen Energien. |
| D1 | [Winkelmodus und Normierung](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0199/GenesisFoilAdjacentTransport.lean#L18), [R249-Profil](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean#L79) | Die Projektorgeometrie bestimmt einen Winkel für ein gewähltes Paar. Die Paarwahl und das Ausführungsprogramm bleiben offen. |
| D2 | [WaveCore](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0092/WaveCore.lean#L10), [Wortablesung](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0096/WaveCoreRead.lean#L8), [Gruppenschritt](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0100/CompletedGroup.lean#L79) | Der Wellenraum und der benannte Ω-Abschluss benötigen eine explizite Abbildung, die die Zeitentwicklung erhält. |
| E | [Geschützter Registertransport](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0212/C109Feeder.lean#L188), [autonomer Gegenversuch](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0159/GenesisEntryObstruction.lean#L186) | Interferenz, Übertragungszeit, Schutz und individuelle Auswahl erfordern getrennte Nachweise. |
| F | [Doppelt abgetastete Uhr](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0212/C109Main.lean#L166), [gleiche Momente](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L173) | Frequenzen von Einzeleinträgen ergeben sich nicht allein aus den mittleren quadratischen Gewichten. |
| G | [Regionalalgebra](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/Interfaces/LocalGlobalBridge/Rootless_Global/G705HaarRegionalAlgebraNet.lean#L107), [Heisenberg-Wirkung](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/Interfaces/LocalGlobalBridge/Rootless_Global/G717HaarRegionalDynamics.lean#L65) | Disjunktheit von Kanten ist keine hergeleitete raumartige Trennung. |
| H | [Alle Anker](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L116), [überlappende Dynamik](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/knowledge/reports/PAPER_H/triple/GLOBAL_TIME.md), [positive Energie und Lokalität](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/knowledge/reports/PAPER_H/triple/LOCALITY.md) | Geschlossene Entwicklung jeder einzelnen Sicht erzwingt unter lokaler Paarungserhaltung ein gemeinsames Vorzeichen. Eine globale Dynamik mit offenem Austausch ist möglich. |

Der [Satz G389](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/Interfaces/LocalGlobalBridge/Rootless_Global/G389EnergyDynamicsNonuniqueness.lean#L50) vergleicht tatsächlich zwei Bijektionen auf einem Paar rationaler Koordinaten. Die Frage der Eindeutigkeit unter zusätzlichen Bedingungen auf dem Ω-Abschluss bleibt davon unberührt. Auf diesem selbst stehen Identität und nichttrivialer [reversibler Response-Schritt](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/Interfaces/LocalGlobalBridge/Rootless_Global/G564HaarReversibleResponseStep.lean#L10) als energieerhaltende Möglichkeiten zur Verfügung. Schon ihre Wirkung auf den unten angegebenen Achsenstart unterscheidet sie.

## 2 · Ein Schritt, mehrere überprüfbare Erscheinungsweisen

**Neu in Lean geprüft.** Die Datei OneOrbit.lean verbindet die endliche Historie der regionalen Algebra mit der echten Iteration auf dem benannten Ω-Energieabschluss. Sei $p=b+2$ die tatsächliche endliche Arität, $P$ der Basisschnitt und $Q$ der am gewählten Kind um eine Aritätsstufe vergrößerte Schnitt. Für die festgelegte Reihenfolge gilt

$$
T=(2P-I)(2Q-I),\qquad \lambda=\frac{p-1}{p^3},\qquad
u=(2\lambda-1,\ 2\sqrt{\lambda(1-\lambda)}).
$$

Die Quelle [FoilNativeFlow](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0200/FoilNativeFlow.lean#L17) liefert die Zweierkoordinaten $z_n=(x_n,y_n)=u^n z_0$ auf einer invariant bleibenden Ebene. Die Schreibweise als komplexes Produkt kürzt hier die reelle Drehmatrix ab. Eine physikalische komplexe Phase wird damit nicht postuliert.

- **Dynamik und Feldaspekt.** Für jede Region $R$, die beide Anker enthält, ist dieselbe Iteration $T^n$ ein Ausdruck der entsprechenden Algebra. Alle Paarungen gemeinsam bewegter Vektoren bleiben gleich. Die Erwartungen in der kantendisjunkten Komplementalgebra bleiben unverändert. $X\mapsto (T^n)^*XT^n$ bleibt für $X$ in der regionalen Algebra in dieser Algebra. Siehe OneOrbit.same_process. Dies gilt für die freie Bewegung, nicht pauschal für die spätere Speicheroperation.
- **Regionale Intensität.** Auf dieser Bahn liefert der ursprüngliche Basisprojektor $x_n^2$. Eine Vierteldrehung in der Ebene liefert stattdessen $y_n^2$. FoilSector.chart_observable und binary_orbit identifizieren diese Werte direkt mit den vorhandenen Projektoren.
- **Kohärenz.** Die Einspeisung in einen binären Speicher liefert nach mindestens einer Schutzrunde die beiden Energien

$$
L_n=\frac{(x_n+y_n)^2}{2},\qquad
R_n=\frac{(x_n-y_n)^2}{2},\qquad
E=L_n+R_n=x_n^2+y_n^2.
$$

Das Vorzeichen von $y_n$ vertauscht beide Gewichte. Der Effekt besteht in Abhängigkeit von der relativen Orientierung zweier Amplituden. Die räumliche Interpretation als zwei Flugwege durch Spalte ist nicht enthalten. In einer weiteren nativen Konstruktion stimmen [kohärente und gemischte Ablesung auf der ganzen getrennten Regionalalgebra](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0115/RegionalCoherence.lean#L79) zunächst überein. Ein [gezielt synthetisierter Ausdruck](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0115/CoherenceTransfer.lean#L175) macht sie anschließend unterscheidbar. Das zeigt, warum lokale Daten die nächste Antwort verfehlen können.

### Die Registerdifferenz erfüllt selbst eine Wellengleichung in diskreter Zeit

Schreibe $A_n=x_n^2-y_n^2$, $D_n=L_n-R_n=2x_ny_n$ und $(C_h,S_h)=u^{2h}$. Die Größen $A_n,D_n$ sind die Koordinaten des Quadrats von $z_n$. Damit folgen

$$
D_{n+h}=C_hD_n+S_hA_n,\qquad
D_{n+2h}+D_n=2C_hD_{n+h}.
$$

OneOrbit.stored_wave, delay_read und Relations.at_sector binden diese Formeln an die **beiden geschützten Register und die tatsächliche Regionalalgebra**. Der Ausdruck $A_n$ entspricht der Differenz des Basisschnitts am Zustand und an seiner Vierteldrehung. Gemeint ist eine Oszillatorrekursion. Es wurde keine räumliche Wellengleichung abgeleitet.

Für jedes $h>0$ ist $S_h\ne0$, denn andernfalls wäre $u^{4h}=1$ im Widerspruch zur nativen Nichtwiederkehr. Daher bestimmen $D_n,D_{n+h}$ das Paar $(A_n,D_n)$ und alle späteren Kontraste, auch bei anderer Schutzdauer. Das ist die in Lean bewiesene Eindeutigkeitsaussage two_times und all_later. Über den gewöhnlichen reellen Zahlen rekonstruiert man $A_n=(D_{n+h}-C_hD_n)/S_h$. Die Abweichung ist bei absoluten Messfehlern bis $\varepsilon$ höchstens $(1+|C_h|)\varepsilon/|S_h|$. Es gibt keine aus bloßem Nichtverschwinden folgende gleichmäßige Stabilität. Aus der Quadratur folgt für den reellen Zwei-Komponenten-Zustand höchstens die Bestimmung bis auf gemeinsames Vorzeichen.

**Beispiel.** Bei $p=2$ und $z_0=(1,0)$ ist $u=(-3/4,\sqrt7/4)$. Zunächst liest man je $1/2$. Einen freien Schritt später sind die Gewichte $(8-3\sqrt7)/16$ und $(8+3\sqrt7)/16$, also ungefähr $0{,}00392$ und $0{,}99608$. Die kleine Zahl ist strikt positiv. Für diesen Start bleiben beide bei jeder endlichen Vorlaufzeit positiv. Die [bereits bewiesene Fehlerschranke](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0212/C109Clock.lean#L577) von $16/p^2$ gilt zusammen mit der speziellen Wahl eines Zeitpunkts bis $2p$. Sie liefert keinen selbst ausgelösten Zeitpunkt.

### Existenz und Eindeutigkeit eines exakt dunklen Registers

SingleDark.single_dark_lane verschärft den Achsentest auf beliebige Eingänge $z_0\ne0$. Pro freier Bahn bei fester Arität kann **höchstens eine** Vorlaufzeit ein exakt dunkles Register liefern. Das gilt auch bei wechselndem Label, verschiedenen Schutzdauern und den im Satz zugelassenen unterschiedlichen Speicherparametern. Denn ein Treffer bedeutet $x_n=\pm y_n$. Zwei Treffer würden eine Drehung zwischen Diagonalen und damit eine Rückkehr nach vierfacher Zeitdifferenz erzwingen. Für $z_0=(1,1)$ gibt es den Treffer schon bei null. Für den Achsenstart gibt es keinen. Beim Nullzustand bleiben beide Register dunkel.

Für $h>0$ verschärft TimePair.delay_floor diese Aussage zu einer Schranke für zwei alternative Vorlaufzeiten,

$$
(L_n+L_{n+h})(R_n+R_{n+h})\ \ge\ E^2\,\bigl(\operatorname{Im}u^h\bigr)^2 .
$$

Die rechte Seite ist bei festem $h>0$ und $E>0$ positiv. Die beiden Zeitpunkte bezeichnen Versuche mit gleicher Ausgangspräparation und unterschiedlicher freier Entwicklung. Der Speicher entnimmt die Amplitude. Eine rückwirkungsfreie Doppelmessung am selben Exemplar folgt daraus nicht.


## 3 · Welche innere Struktur überlebt die Delokalisierung?

**Neue Lean-Sätze über zwei Eingänge.** Für zwei gemeinsam gedrehte Spalten $z=(x,y)$ und $w=(s,t)$ bleibt die orientierte Fläche

$$
W=xt-ys
$$

erhalten. Auch ihre Gram-Matrix bleibt konstant. Addiert man die beiden Linksenergien zu $L$ und die beiden Rechtsenergien zu $R$, so gilt zu jeder freien Vorlaufzeit exakt

$$
LR=W^2+\frac14 A^2,\qquad A=(x^2-y^2)+(s^2-t^2),
\qquad LR\ge W^2 .
$$

Die Symbole rechts bezeichnen die beiden Spalten derselben Zeit. Der Ausdruck $W$ kann schon aus der Ausgangspräparation genommen werden. Das ist der Inhalt von Relations.internal, TwoInputs.exact_product und product_floor. Für $z=(1,0)$ und $w=(0,1)$ ist $W=1$ und die addierten Ausgänge bleiben $L=R=1$. Für parallele Spalten verschwindet die untere Schranke. Das erzwingt noch keinen Treffer.

Es gibt einen konkreten diagnostischen Gewinn. Bei $D=L-R$ und $E=L+R$ liefert Relations.composite_lag

$$
(D_{n+h}-C_hD_n)^2+S_h^2(D_n^2+4W^2)=S_h^2E^2.
$$

Mit $E$ und zwei exakten Kontrasten lässt sich somit $W^2$ bestimmen, ohne jede Spalte einzeln abzulesen. Das orientierte Vorzeichen bleibt unbestimmt. Das Verfahren setzt voraus, dass die beiden Komponenten getrennt übertragen und ihre Intensitäten addiert werden. Bei einer kohärenten Addition der Amplituden vor dem Register treten zusätzliche Kreuzterme auf. Allgemein sind dies zwei mathematische Eingänge. Die Behauptung, sie seien innere Freiheitsgrade **eines** Moleküls, wäre eine weitere Modellannahme.

**Konsequenz für den C₆₀-Gedanken.** Ein internes Profil, das in beiden äußeren Alternativen gleich ist, kann bei beliebig vielen internen Komponenten einen gemeinsamen Faktor besitzen. Dann sind die beiden Zeilen der Amplitudenmatrix proportional und jede zweispaltige Fläche verschwindet. Dieser Fall erlaubt vollständigen Kontrast. Unterschiedliche interne Profile begrenzen die Löschung. In der reellen Erweiterung auf mehrere Spalten ist der entsprechende Term die Summe der quadrierten Minoren, denn $\|X\|^2\|Y\|^2-(X\cdot Y)^2=\sum_{i<j}(X_iY_j-X_jY_i)^2$. Das ist eine algebraische Folgerung. Weder Bindungsenergie, interne Anregungslücken noch ein C₆₀-Hamiltonoperator sind damit hergeleitet.

### Ein bereits vorhandener autonomer Gegenversuch

Die [Definition ffAutoDual](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0154/SharedRecordAutonomousDual.lean#L29) legt ein festes Wort mit Verschiebung und Speicher fest. Für zwei passend gewählte Phasen gilt [ein exklusiver, mit dem Alter verfolgbarer Ersteintrag](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0154/SharedRecordAutonomousDual.lean#L166). Genau dieses Wort trägt auch [einen anfangs vollständig dunklen Einheitszustand mit zwei persistenten Erstgewichten](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0159/GenesisEntryObstruction.lean#L149). Ihre Werte sind $4/9$ und $1/9$. Das übrige Gewicht des zugehörigen komplementären Effekts beträgt $4/9$. Es ist kein dritter beobachteter Klick. Die Definition der vollständigen Dunkelheit verlangt beide Schnitte und alle ursprünglichen Altersmarken. Der Nachweis liest später die mitbewegten ersten Marken. Die [bereits bewiesene untere Schranke](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0159/GenesisFirstDetectorEffects.lean#L91) des komplementären Effekts beträgt sogar für alle Eingänge mindestens vier Neuntel der Eingangsenergie. Die Identifikation mit den Erstgewichten verwendet dabei die Dunkelheitsbedingung.

Der native Satz [ff_additive_preparation_cannot_force_exclusive](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0159/GenesisEntryObstruction.lean#L35) erklärt den Mechanismus. Erlaubt eine additiv abgeschlossene Präparationsklasse beide reinen Alternativen, lässt die Summe beide Erstamplituden bestehen. Die Voraussetzung der Additivität darf man einer normierten Präparationsmenge nicht einfach zuschreiben. Der explizite normierte Zeuge sichert den Einwand in diesem Modell auch ohne diese Annahme. Der [Vergleich zweier Ensembles](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L126) zeigt darüber hinaus, dass selbst gleiche quadratische Momente mit unterschiedlicher Anzahl besetzter Register vereinbar sind. Für MI1/MI2 fehlen weiterhin das individuelle Ereignis und sein Häufigkeitsgesetz.

## 4 · Warum sich die bisherigen Wellen-, Transport- und Phasenbegriffe nicht frei identifizieren lassen

### Zwei verschiedene Arten der Wellenbrücke

[GenesisMassTransport](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0163/GenesisMassTransport.lean#L129) liest nur die Werte an $[c]$ und $[c,c]$ der zweiten Komponente für die binäre Arität. Der Satz über das negative Generatorquadrat realisiert dort die Raten 1 und 2. Führt der longitudinale Schritt $V$ die erste normierte Mode $e_0$ in $e_1$ über, so erzwingt jede zu diesen Werten passende Fortsetzung $L$ den Defekt $\langle e_1,(LV-VL)e_0\rangle=1$. Gleichwohl erhält die [separat konstruierte Translation](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0163/GenesisResponseTransportGap.lean#L95) endliche Pakete aus $n$ Einheitsmoden bei Energie $n$ unter Verschiebung. Die Anzahl $n$ und die Normierung sind gewählt. Die lineare Skalierung erlaubt weiterhin beliebige reelle Amplituden.

**Neues exaktes Kriterium.** Für den in WaveCore definierten rationalen Schritt

$$
M(k,r)=\begin{pmatrix}a&b\\-rb&a\end{pmatrix},\qquad
a=\frac{1-k^2r}{1+k^2r},\qquad b=\frac{2k}{1+k^2r}
$$

und von null verschiedene Nenner beweist WaveIntertwiner.exists_iff

$$
\exists\,T\ne0\text{ linear über QStar mit }TM(k,r)=M(l,s)T
\quad\Longleftrightarrow\quad k^2r=l^2s.
$$

Die gemeinsame Rekursion zweiter Ordnung erzwingt dieselbe Spur schon bei singulärem $T\ne0$. Umgekehrt genügt die Diagonalmatrix mit Einträgen $l,k$, bei zwei Nullschritten die Identität. Für $r=1,s=2$ gibt es über den rationalen Skalaren nur die Kombination zweier Nullschritte als Lösung. Über den reellen Zahlen bleibt die Bedingung $k^2=2l^2$ erfüllbar. Keine allgemeine Transportunmöglichkeit folgt daraus.

Eine stärkere positive Brücke steht schon im akzeptierten, noch separat geführten Kandidaten [WaveBridge.adjacent_orbit](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/candidates/CR-chatgpt-66c3a1308a784c0abb33c78e6b539e7c/f34cd5fa93444a129e3b75cbabcb4284/WaveBridge.lean#L339). Er stellt die ganze benachbarte Bahn im dortigen Winkelblock als Cayley-Schritt mit $k=1/\lambda$, $r=\lambda(1-\lambda)$ dar. Das oben bewiesene Kriterium erklärt unmittelbar die Schwierigkeit, verschiedene solche Winkelblöcke zu synchronisieren. Das Produkt $k^2r=(1-\lambda)/\lambda$ ist für verschiedene $\lambda$ verschieden.

### Eine Phasendrehung ist für die ursprünglichen Ablesungen sichtbar

Setze $E_a(x)=\|P_a x\|^2$. Auf dem unveränderten reellen Ω-Abschluss liefert SectorRead.affine_iff für beliebige Abbildungen $T$ die vollständige Klassifikation

$$
\bigl[\ \forall a,x,y:\ E_a(Tx-Ty)=E_a(x-y)\ \bigr]
\ \Longleftrightarrow\
\bigl[\ T(x)=T(0)+x\ \forall x\ \bigr]\ \lor\
\bigl[\ T(x)=T(0)-x\ \forall x\ \bigr].
$$

Dazu wird $T(0)$ abgezogen und durch Polarisation der native Satz [RegionalRigidity.common_sign](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L116) zugänglich. Bei additivem $T$ genügen bereits die Einzelenergien. Die Aussage verbietet keinen Austausch zwischen Regionen, weil dabei die Einzelenergien gerade variieren dürfen.

Für jede normierte binäre Schalenmode $e$ gilt mit Eltern- und zwei Kinderschnitten

$$
E_{\rm Eltern}(x)-E_0(x)-E_1(x)=\langle x,e\rangle^2.
$$

Stimmen alle Einzelenergien eines $x$ mit denen von $e$ überein, folgt bereits $x=\pm e$ (mode_fiber). Daher kann keine Abbildung $J$ mit $J^2=-I$ alle diese Energien beim Übergang von $e$ zu $Je$ erhalten. Diese qualitative Aussage verlangt nicht einmal Linearität von $J$. Erhält $J$ zusätzlich die Paarungen, ist die Schalenablesung an $e$ gleich 1 und an $Je$ gleich 0. Mindestens eine der drei ursprünglichen Ablesungen unterscheidet sich um mindestens $1/3$. Jeder Ersatz, der auf beiden Repräsentanten denselben Wert je Ablesung liefert, hat daher maximalen absoluten Fehler mindestens $1/6$ über diese sechs Werte. Bei der Schale selbst beträgt die Fehlerschranke $1/2$.

Das begrenzt die Gleichsetzung der Drehung mit einer unbeobachtbaren globalen Phase. Es lässt geänderte Effekte, einen größeren Träger und die Deutung als physisch unterscheidbare relative Phase offen.

### Was die jüngsten Kandidaten zusätzlich leisten

Im Quellcode [MarkSpan.dense](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/candidates/CR-chatgpt-20b40093dcff4705ad7fac080905bf1d/4c79af4b39b2434494fb3b742d9b298e/MarkSpan.lean#L181) ist das Ziel vor der endlichen Synthese quantifiziert. [ResponseTurns.exact_window](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/candidates/CR-chatgpt-91d2748ca89c4cd79d6655c6abd244db/137ac5e1400b41c79e391eede37f1ba8/ResponseTurns.lean#L93) gibt eine echte isometrische Algebraausführung für das jeweils festgelegte Fenster. [InvariantPlanes.extension_iff](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/candidates/CR-chatgpt-91d2748ca89c4cd79d6655c6abd244db/137ac5e1400b41c79e391eede37f1ba8/InvariantPlanes.lean#L225) lässt bei der dort geforderten Ebeneninvarianz lediglich die beiden reellen Einheitsphasen zu. Die [Folgearbeit zu CL-213](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/candidates/CR-dot-9ff1d87b698045a3964ee1f93d53bbbc/8014c0ebebfd44de88065257f650237b/SelectedEdgeGrid.lean#L102) liefert eine gewichtete Fehlerschranke bei festem endlichen Alphabet und Wortbudget. Eine einheitliche Schranke für wachsende Budgets wäre eine stärkere Aussage. Diese Kandidaten wurden hier an ihren Definitionen und Endpunkten geprüft. Die neuen Beweise importieren ausschließlich native Module und die mitgelieferten neuen Dateien.


## 5 · Globaler Test für den gewichteten Shift aus Paper H

**Eigene analytische Herleitung, nicht in Lean formalisiert.** Sie verwendet die gewöhnliche reelle Kantenrealisierung $\mathcal H=\ell^2(\mathcal E;\mathbb R)$, die orthogonalen harmonischen Sektorprojektionen aus [MIX, Abschnitt 1](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/knowledge/reports/PAPER_H/transport/MIX.md) und die besondere Gewichtswahl aus [GLOBAL_TIME, Abschnitt 2](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/knowledge/reports/PAPER_H/triple/GLOBAL_TIME.md). Die natürlichen Parameter sind die geordnete Auswahl der Kinder und eine reelle Gruppenzeit $t$. Die Zuordnung der kumulierten Quadratsummen zur sichtbaren Energie, der Ausführungsplan und die Kalibrierung dieser Zeit sind dort zusätzliche Vorgaben. Die folgenden Resultate setzen direkt beim gewählten Generator an und benötigen keinen Beweis für die Realisierung durch die endlichen Programme.

Für die Kinderkanten $f_j(e)$ einer Kante $e$ sei

$$
Se=\sum_{j\ge0}w_j f_j(e),\qquad K=S-S^*,\qquad U(t)=\exp(tK),
$$

$$
\rho_q=1-1/q,\quad w_0^2=w_1^2=1/8,\quad
w_j^2=\rho_{j+1}^2-\rho_j^2\quad(j\ge2),\quad w_j\ge0.
$$

Die Spalten von $S$ sind orthonormal. Die Quadratsummen bis $j<q$ sind $\rho_q^2$ und $\sup_j w_j^2=7/36$. Insbesondere ist $U(t)$ eine orthogonale Gruppe. Sie ist eine konkrete Alternative zu den Schritten des vorigen Abschnitts. Eine Identifikation der beiden Dynamiken wird **nicht** verwendet.

### 5.1 · Welche Struktur erhalten bleibt

Auf jeder Einheitskante geht $(S^*)^n$ wegen der eindeutigen Elternkette mit Norm höchstens $(\sup w_j)^n$ gegen null, somit durch Dichte und Kontraktivität auf jedem festen Vektor. Für $\mathcal W=\ker S^*$ und $P_{\mathcal W}=I-SS^*$ liefert Teleskopieren

$$
I-S^N(S^*)^N=\sum_{n<N}S^nP_{\mathcal W}(S^*)^n,\qquad
\mathcal H=\bigoplus_{n\ge0}S^n\mathcal W .
$$

Jeder Zustand schreibt sich eindeutig $x=\sum S^nu_n$. In dieser Darstellung wirkt $K$ durch dieselbe antisymmetrische Nachbarkopplung auf den Index $n$ und als Identität auf den inneren Faktor. Die Matrix der inneren Beziehungen

$$
\Gamma_x=\sum_{n\ge0}|u_n\rangle\langle u_n|
$$

konvergiert in Spurnorm wegen $\sum\|u_n\|^2=\|x\|^2$. Für jedes $v\in\mathcal W$ bleibt $\sum_n|\langle v,u_n\rangle|^2$ erhalten, weil die reelle orthogonale Gruppe nur den Folgenindex mischt. Polarisation gibt $\Gamma_{U(t)x}=\Gamma_x$. Dieses Profil ist aus der Dynamik und dem Zustand gewonnen. Verschiedene räumliche Verteilungen können dasselbe Profil haben. Es ist kein eindeutiger Identitätsausweis eines individuellen Objekts.

Für zwei aus demselben Knoten $a$ austretende Einheitskanten $e_0,e_1$ liegt $g=(e_0-e_1)/\sqrt2$ wegen $w_0=w_1$ in $\mathcal W$. Die Projektion

$$
Q_g=\sum_{n\ge0}|S^ng\rangle\langle S^ng|
$$

kommutiert mit $S,S^*,K$ und mit der aus $K$ polar gewonnenen komplexen Struktur. Die letzte Behauptung folgt über das Kommutieren mit dem Betrag von $K$ und dessen dichten Bildraum. $Q_g$ ist im vollen Nachfahrenkegel getragen. Es benötigt unbeschränkte Tiefe und alle vorkommenden Kinder. Die innere Richtung kann somit stabil bleiben, während sich das Profil über Generationen verteilt. Die Wahl der Richtung ist von der Präparation abhängig. Eine Wechselwirkung, welche mehrere Komponenten gegen Störungen bindet, ist hier nicht bewiesen.

### 5.2 · Warum diese Dynamik keine exakte endliche Schwingungsmode trägt

In der gewöhnlichen Komplexifizierung macht die Diagonalkonjugation mit $i^n$ den Operator $iK$ zur Nachbarschaftsmatrix der Halbgeraden. Die orthonormale Sinusbasis $\sqrt{2/\pi}\sin((n+1)\theta)$ bildet diese Matrix nach der Additionsformel auf Multiplikation mit $2\cos\theta$ ab. Die Multiplizität ist $\mathcal W$. Das Spektrum ist rein absolut stetig. Die Niveaumengen von $2\cos\theta$ und von $\exp(-2ih\cos\theta)$ haben für festes $h\ne0$ Maß null. Ein endlichdimensionaler, von null verschiedener invarianter Unterraum würde nach Komplexifizierung einen Eigenvektor liefern. Daher gibt es keinen solchen Unterraum, auch bei diskreter Abtastung mit festem Nichtnullschritt.

Folglich lässt sich der feste zweidimensionale Oszillator aus Abschnitt 2 nicht durch eine von null verschiedene zeitunabhängige lineare Abbildung exakt mit diesem $U(h)$ verflechten. Diese Aussage über exakte Invarianz schließt offene Kompressionen, zeitabhängige Einbettungen, endliche Näherungen und verteilte Pakete nicht aus.

Auch ein starr mitbewegtes Profil ist für labeltreue Verschiebungen eingeschränkt. Jede orthogonale Verschiebung $V$, die mit $S$ kommutiert, respektiert $\mathcal W$ und wirkt auf allen Schichten durch dasselbe $V_{\mathcal W}$. Für einfache Tensoren ist jeder Matrixeintrag von $V^{-1}U(t)$ durch eine Konstante mal den Betrag des oszillierenden Integrals zweier fester radialer Faktoren beschränkt. Dieses geht durch Variablenwechsel $r=2\cos\theta$ und das Riemann-Lebesgue-Lemma gegen null. Durch Dichte gilt das schwach und gleichmäßig in solchen $V$. Die [Translation der Kanten](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0119/SelectionTransport.lean#L22) erhält die Labels. Ein endliches Profil mit $U(h)T=VTM$ würde für $(V^{-1}U(h))^n=V^{-n}U(nh)$ einen endlichdimensionalen isometrischen Teilraum besitzen. Das widerspricht dem schwachen Verschwinden. Damit lassen sich die starren Translationspakete aus Abschnitt 4 auch im entsprechend mitbewegten System nicht identifizieren.

### 5.3 · Satz über alle mitbewegten Sektoren beschränkter oder sublinear wachsender Breite

Sei $D_{a,q}$ die Koordinatenmaske des ausgewählten $q$-ären Nachfahrenbaums, $P_{a,q}$ die tatsächliche harmonische Projektion. [G706](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/Interfaces/LocalGlobalBridge/Rootless_Global/G706HaarRegionalBoundaryObstruction.lean#L26) liefert die Auslassung fremder Kanten. Daher $P_{a,q}=P_{a,q}D_{a,q}$.

Die Pfade in $S^Ne$ können vor dem Eintritt in den ausgewählten Baum nur einer eindeutigen Route zum Anker folgen. Danach sind jeweils die ersten $q$ Kinder zulässig. Die zugelassene Quadratsumme je Schritt ist höchstens $\rho_q^2$, da sogar $\sup_j w_j^2<1/4\le\rho_q^2$. Verschiedene Startkanten haben für dasselbe $N$ disjunkte Nachfahren. Somit gilt gleichmäßig über die Anker

$$
\|D_{a,q}S^N\|\le\rho_q^N,\qquad
\|P_{a,q}U(t)x\|\le
\|(I-S^N(S^*)^N)U(t)x\|+\rho_q^N\|x\|.
$$

Der erste Summand verschwindet für $N=o(|t|)$. Zunächst nehme man eine endliche Summe glatter, im Inneren von $(0,\pi)$ kompakt getragener Sinusdaten mit Werten in $\mathcal W$. Die Phasenableitungen von $\pm(n+1)\theta-2t\cos\theta$ sind für $n<N$ auf diesem Träger im Betrag mindestens $\delta |t|$ für geeignetes $\delta>0$. Einmalige partielle Integration gibt gleichmäßig $O(|t|^{-1})$ je Koeffizient. Die Quadratsumme ist $O(N/t^2)$. Kontraktivität und Dichte entfernen die Glattheit. Die ersten $N$ Schichten können unendlichdimensional sein, weshalb der Verweis auf endlich viele einzelne Matrixeinträge allein nicht genügen würde.

Wähle nun $N=\lfloor\sqrt{q(t)|t|}\rfloor$. Wenn $q(t)=o(|t|)$, ist $N=o(|t|)$ und $N/q(t)\to\infty$. Die zweite Schranke geht wegen $\rho_q^N\le e^{-N/q}$ ebenfalls gegen null. Damit ist für **jedes feste** $x$

$$
\boxed{\displaystyle
\sup_{a,\ 2\le p\le q(t)}\|P_{a,p}U(t)x\|\longrightarrow0.}
$$

Die Aussage gilt sogar für die ganze Kantenmaske. Sie ist punktweise in $x$ und keine Konvergenz in Operatornorm. Zu jedem Zeitpunkt kann der Anfangszustand mit der Umkehrgruppe neu gewählt werden. Eine Sicht bedeutet hier die Zahl zugelassener Kinder an jedem Knoten bei unbegrenzter Tiefe. Die Schranke misst weder eine metrische Entfernung noch eine physikalische Geschwindigkeit.

### 5.4 · Was bei linear wachsender Sicht tatsächlich sichtbar bleibt

Für das konkrete $g$ aus Abschnitt 5.1 sei $U(t)g=\sum u_n(t)S^ng$ mit skalaren Koeffizienten. Durch disjunkte Generationen erhält man die exakte Maskenenergie

$$
M_q(t)=\|D_{a,q}U(t)g\|^2=\sum_{n\ge0}|u_n(t)|^2\rho_q^{2n}.
$$

**Kontrolle der harmonischen Projektion.** Schreibe $y=D_{a,q}U(t)g$ und $C$ für die orthogonale Projektion auf den summenfreien Anteil jeder Kinderzeile. Die Startzeile ist ausgeglichen. In jeder späteren Zeile sind die Einträge proportional zu $(w_j)_{j<q}$. Deshalb

$$
\|(I-C)y\|\le\frac{\sum_{j<q}w_j}{\sqrt q\,\rho_q}\|y\|=o(1)\|y\|.
$$

Die Konvergenz folgt durch Aufteilen in einen festen Anfang und einen beliebig kleinen $\ell^2$-Rest. Die gleichmäßige Fortsetzung $T_q$ eines Kantenwerts auf die $q$ Nachfolger mit je einem $q$-tel hat Norm $1/\sqrt q$. Für eine ausgeglichene Zeile ist $\sum_{k\ge0}T_q^k$ genau die harmonische Fortsetzung der Kantendifferenzen aus den [balancierten Profilen](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/GlobalOmega/FreeResponse/Rootless_Global/G255NoteSectorProfiles.lean#L70). Die Aussage für alle Zeilen folgt durch Abschluss. Die Summe $v=\sum_{k\ge0}T_q^kCy$ liegt daher im Bild von $P_{a,q}$ und $\|v-Cy\|\le\|Cy\|/(\sqrt q-1)$. Somit geht die Differenz zwischen Maskenenergie und Projektionsenergie für $q\to\infty$ gleichmäßig in $t$ gegen null. Bei festem kleinen $q$ dürfen beide Messgrößen erheblich voneinander abweichen.

**Verteilung der Generationen.** Nach der Phasentransformation aus 5.2 entspricht der Halbgeradenindex $n$ auf der ganzen Geraden dem ungeraden Paar aus den Positionen $\pm(n+1)$ mit entgegengesetzten Vorzeichen und Faktor $1/\sqrt2$. Das normierte Fourierbild des Starts hat $|f(\theta)|^2=2\sin^2\theta$ zum Maß $d\theta/(2\pi)$. Setze $f_t=e^{-2it\cos\theta}f$. Für die mit den quadrierten Fourierkoeffizienten gewichtete Position $k$ gilt bei $t\to+\infty$

$$
\mathbb E(e^{i\xi k/t})=\int\overline{f_t(\theta)}f_t(\theta+\xi/t)\frac{d\theta}{2\pi}
\longrightarrow\int |f(\theta)|^2e^{2i\xi\sin\theta}\frac{d\theta}{2\pi}.
$$

Dies folgt durch dominierte Konvergenz. Nach dem Stetigkeitssatz für charakteristische Funktionen konvergiert $|k|/t$ in Verteilung gegen $2|\sin\theta|$ unter diesem Maß. Die Gewichte im Betrag sind für negative Zeit gleich. Nun ist $\rho_q^{2n}=\rho_q^{-2}\exp(-\beta_t |k|/|t|)$ mit $\beta_t=-2|t|\log\rho_q$. Bei $q(t)/|t|\to c\in(0,\infty)$ konvergiert $\beta_t$ gegen $2/c$. Die Exponentialtests konvergieren gleichmäßig auf der positiven Halbachse. Daher

$$
\boxed{\displaystyle
\lim \|P_{a,q(t)}U(t)g\|^2=
\frac2\pi\int_0^\pi\sin^2\theta\,
e^{-4\sin\theta/c}\,d\theta.}
$$

Bei superlinear wachsendem $q$ folgt der Grenzwert 1 durch Straffheit der skalierten Positionen. Bei sublinearem Wachstum gilt 5.3. Die positiven Grenzwerte sind für diesen festen Start und diesen Anker hergeleitet. Sie gelten nicht automatisch für jede Präparation.

| Breite bei $t=2048$ | Kantenmaske | Harmonischer Sektor | Grenzwert der jeweiligen Familie |
|---|---:|---:|---:|
| $q=4$ | $3{,}48\cdot10^{-10}$ | $1{,}75\cdot10^{-11}$ | 0 |
| $q\approx\sqrt{t}$ | $4{,}27\cdot10^{-7}$ | $1{,}97\cdot10^{-7}$ | 0 |
| $q=t$ | 0,04667 | 0,04459 | 0,04665 |
| $q=2t$ | 0,19648 | 0,19131 | 0,19643 |
| $q=4t$ | 0,43494 | 0,42815 | 0,43486 |
| $q$ gerundet aus $t^{3/2}$ | 0,92785 | 0,92569 | 1 |

Die Spalten zwei und drei sind numerische Kontrollen. Die letzte Spalte verwendet die analytische Formel und numerische Quadratur bei endlichem $c$.


### 5.5 · Dauerhafte Information und der Abschluss der Response-Algebra

Sei $\mathcal A$ der Operatornormabschluss der real dargestellten [R181-Ausdrücke](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/Interfaces/LocalGlobalBridge/Rootless_Global/G685HaarGeneratedResponseAlgebra.lean#L11). Ersetze in einem endlichen Ausdruck $X$ alle Sektoren durch null und die Einheit durch 1. Der entstehende Skalar sei $\sigma(X)$. Für jeden festen Zustand folgt aus 5.3 durch strukturelle Induktion

$$
\|(X-\sigma(X)I)U(t)x\|\to0 .
$$

Für das Produkt verwendet man $XY-\sigma(X)\sigma(Y)I=X(Y-\sigma(Y)I)+\sigma(Y)(X-\sigma(X)I)$. An einem Einheitsvektor erhält man $|\sigma(X)|\le\|X\|$. Damit ist $\sigma$ unabhängig vom repräsentierenden Ausdruck und setzt sich stetig auf $\mathcal A$ fort. Die Abschätzung geht durch gleichmäßige Normapproximation auf jedes feste $X\in\mathcal A$ über,

$$
U(-t)XU(t)\ \xrightarrow{\rm stark}\ \sigma(X)I.
$$

Zwei normierte Anfangszustände können durch dieselbe feste Ablesung aus diesem Abschluss asymptotisch nicht mehr unterschieden werden. Jedes Element dieses Abschlusses, das mit der gesamten Gruppe kommutiert, ist skalar. Insbesondere kann $U(h)$ für $h\ne0$ selbst nicht in diesem Normabschluss liegen. Die starke Konstruktion durch immer längere Programme in Paper H ist damit vereinbar.

Das erhaltene $Q_g$ aus 5.1 ist eine nichttriviale Projektion. Testet man $Q_g-X$ auf $U(t)g$ und auf der Entwicklung eines Einheitsvektors im orthogonalen Komplement ihres Bilds, erhält man

$$
\|Q_g-X\|\ge\max\{|1-\sigma(X)|,|\sigma(X)|\}\ge\tfrac12 .
$$

Die Wahl $X=I/2$ erreicht den Abstand, somit $\operatorname{dist}(Q_g,\mathcal A)=1/2$. Dieselbe Argumentation funktioniert für jede nichttriviale erhaltene orthogonale Projektion.

**Gegenprobe über starke Approximation.** [JointResponseFiniteRanks](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0150/JointResponseFiniteRanks.lean#L151) gibt Dyaden der Form $|Xv\rangle\langle Yv|$ und Totalität der verwendeten Orbitfamilie. In der klassischen Hilbertrealisierung mit den dortigen dichten Kanten- und Blockfamilien folgt die Approximation aller endlichen Ränge in Norm. Man kann den nötigen Dichteschritt auch direkt kontrollieren. Für eine endliche Liste von Kanten wähle man einen gemeinsamen Vorfahren und eine Breite, die alle Pfade enthält. Jede dieser Kanten lässt sich bis auf Vorzeichen durch den normierten lokalen Kontrast mit Fehler $\sqrt{2/q}$ annähern. Die beiden Vektoren jeder Kontrastdyade liegen in einem gemeinsamen Sektor. Die Totalität dort folgt aus [GlobalCommutant](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0100/GlobalCommutant.lean#L33) und der Darstellung der balancierten Blöcke, die Dyaden aus [p3jr_all_chart_dyads](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_III/Phase3_0150/JointResponseFiniteRanks.lean#L128). Die Operatornorm einer Dyade ist das Produkt der Vektornormen. Die endlichen Partialsummen von $Q_g$ liegen daher im Normabschluss und konvergieren stark gegen $Q_g$.

Auf jeder kompakten Bahnstrecke eines festen Zustands ist diese Approximation gleichmäßig möglich, denn die Projektionsfehler sind kontraktiv und man kann eine endliche Überdeckung verwenden. Kein einzelner fester Ausdruck realisiert diesen Zugriff gleichmäßig auf beliebig lange Zeit und alle Präparationen. Ein mitbewegter Speicher mit altersabhängigem Lesekopf ist eine andere Messanordnung. Ein Nachweis seiner intrinsischen Erzeugung und seiner Kosten fehlt.

### 5.6 · Was mit positiver Phase und Ausbreitung geschieht

Zwei weitere analytische Kontrollen schärfen den Feldvergleich.

**Phaseninvarianz.** In der Darstellung aus 5.2 wirkt die polare Struktur $J_0$ von $K$ durch $-i\,\operatorname{sgn}(\cos\theta)$. Ist ein Vektor $y$ in einer Vereinigung von $m$ Masken der Breite höchstens $q$ getragen, dann gilt per Adjunktion aus 5.3 $\|(S^*)^ny\|\le\sqrt m\,\rho_q^n\|y\|$. Hierzu zerlegt man die Vereinigung in disjunkte Teile. Seine Sinusreihe nach der Wold-Zerlegung konvergiert deshalb analytisch in einem offenen Streifen um die reelle Achse. Gälte dasselbe für $J_0y$, müssten beide analytischen Funktionen auf den beiden Seiten von $\pi/2$ mit entgegengesetzten Faktoren proportional sein. Anwendung des Identitätssatzes auf jede skalare Paarung erzwingt $y=0$. Für jeden endlichen R181-Ausdruck liegt das Bild von $X-\sigma(X)I$ im Bereich der endlichen Vereinigung seiner Masken. Kommutiert $X$ mit $J_0$, ist dieses Bild $J_0$-invariant, also null. Der Schluss gilt für endliche Ausdrücke und bei fester endlicher Maskenvereinigung auch für ihren Normabschluss. Er darf nicht auf den gesamten Normabschluss mit unbeschränkt wachsenden Masken übertragen werden.

**Ausbreitung.** Für eine Kante $f$ in $d$ Schritten unter $e$ gibt es genau einen kürzesten gerichteten Pfad. Die Exponentialreihe liefert

$$
\langle f,U(t)e\rangle=\frac{t^d}{d!}\prod_{j\ \text{entlang des Pfads}}w_j+O(t^{d+1}).
$$

Für jedes feste $d$ ist dies bei hinreichend kleinen positiven Zeiten von null verschieden. Für zwei Kantenträger im Abstand mindestens $d$ ist die Norm des Übergangs höchstens $\sum_{n\ge d}(2|t|)^n/n!$ wegen $\|K\|\le2$. Man erhält kleine Fernanteile und keinen strikt endlichen Ausbreitungsradius für Kantenamplituden. Daraus allein folgt weder eine Aussage über experimentell übertragbare Signale noch eine Aussage über relativistische Mikrokausalität. Die Algebra räumlich getrennter Messungen und ein physikalisches Kausalitätskriterium wären zusätzlich zu konstruieren.

## 6 · Fachliches Urteil und nächste entscheidende Prüfungen

| Beanspruchter Aspekt | Belastbarer Zwischenstand | Verbleibende entscheidende Prüfung |
|---|---|---|
| Welle | Exakte Drehung, Kreuzterm und zeitliche Rekursion am selben regionalen Schritt | Ausbreitung, Dispersion und Kalibrierung aus der ausgewählten globalen Dynamik ableiten |
| Individualität | Erhaltene Gram-Daten und ein inneres Profil, bei der Translation auch verschiebbare endliche Pakete | Ein operationales Identitätskriterium über wiederholte Wechselwirkungen auf demselben Träger konstruieren |
| Zusammensetzung | Quantitative Grenze durch erhaltene innere Unterschiede | Interne Freiheitsgrade, Bindung und Stabilität gegenüber Störungen aus der Dynamik gewinnen |
| Feld | Regionalalgebra mit disjunkter Kommutation und lokaler Heisenberg-Wirkung | Raumzeitbezug, Kausalität, Kovarianz und zugängliche phaseninvariante Effekte zugleich zeigen |
| Messung | Kontrollierter Eintrag, Phasenabhängigkeit, nachgewiesene Doppelbelegung | Autonome Auslösung, genau ein tatsächliches Ergebnis und ein daran geprüftes Häufigkeitsgesetz |
| Zeit | Ein Schrittindex oder eine bedingt gewählte Gruppe | Warum gerade diese Reihenfolge, Gewichte, Auslesungen und dieselbe physikalische Uhr entstehen |

**Priorität für den nächsten Test.** Der präziseste noch offene Übergang ist ein Speicher, der auf dem tatsächlich gewählten globalen Prozess arbeitet. Für den gewichteten Shift ist ein zeitunabhängiger, dauerhaft unterscheidender Eintrag aus $\mathcal A$ ausgeschlossen. Eine untersuchbare Alternative ist ein intern erzeugter Lesekopf mit eigener Zustandsentwicklung. Sein Zugriff müsste ohne von außen vorgegebenes $n$, $q(t)$ oder Ziel-Label nachgewiesen werden. Für endlich viele beschränkt gewichtete Sektorablesungen mit sublinearer Breite schließt 5.3 eine dauerhaft positive Energie aus. Eine andere Dynamik mit rückgekoppeltem Speicher müsste erneut an den gleichen Gegenbeispielen geprüft werden. Schon die Forderung nach einer für alle Sektoren unsichtbaren globalen Vierteldrehung scheitert unabhängig vom Shift.

Der Ausdruck „Prozess“ legt für sich keine Messregel fest. Ein Modell muss angeben, welche zwei Präparationen durch die erlaubten Beobachtungen unterscheidbar sind, welche Dynamik aus den Grundoperationen folgt und welche Daten eine Wiedererkennung erlauben. Die Herleitung einer intrinsischen Bindung, einer physikalischen Teilchenzahl oder eines universellen Einzelausgangs ist mit den vorliegenden Sätzen nicht nachgewiesen.

## 7 · Prüfung und Reproduktion

Die Quellen in den verlinkten GitHub-Pfaden sind auf genau einen Stand festgelegt. Alle acht neuen Module im Prüfpaket sind separate Arbeitsdateien außerhalb der registrierten CNNA-Bibliotheken. Ihr damaliger Prüflauf änderte weder die Forschungsdatenbank noch den Freigabestatus. Die Beweise verwenden den nativen Kern ohne Mathlib. Ein gezielter Lake-Build für 31 Ziele mit ihren Abhängigkeiten wurde erfolgreich abgeschlossen. Die kombinierte Ausgabe nennt 1.298 Lake-Jobs. Diese Zahl ist weder eine Zahl semantisch geprüfter Module noch ein vollständiger Projektbuild.

| Modul | Öffentliche Sätze | Gegenstand |
|---|---:|---|
| WaveIntertwiner.lean | 7 | Kriterium für lineare Kopplungen und binäre Ratensperre |
| SectorRead.lean | 17 | Regionale Abstände, Vorzeichen und Phasenfehler |
| FoilSector.lean | 7 | Konkrete Basisablesung und binäre Schale |
| SingleDark.lean | 7 | Höchstens ein Zeitpunkt mit dunklem Register |
| OneOrbit.lean | 11 | Historie, Ablesungen, Rekursion und Rekonstruktion |
| Relations.lean | 4 | Innere Fläche und Identifikation aus zwei Zeitpunkten |
| TwoInputs.lean | 3 | Exakte Produktformel und untere Schranke |
| TimePair.lean | 5 | Übertragung der Schranke auf zwei Vorlaufzeiten |

Die Kompilation aller acht Dateien lief mit Warnungen als Fehlern. Unter den 61 öffentlichen Sätzen meldete die Axiomabfrage 59-mal ausschließlich propext und Quot.sound, einmal nur Quot.sound und einmal keine Axiome. Für die Zählung und Auslieferung wurden die endgültigen Quellen in einem neuen Ausgabeverzeichnis geprüft. `leanchecker` hat anschließend alle acht Module einzeln aus ihren Importen wiederholt. Die beiden Endmodule TimePair und WaveIntertwiner bestanden außerdem `leanchecker --fresh` einschließlich ihrer jeweiligen transitiven Importe aus einer leeren Umgebung. Zusammen erfassen sie alle acht neuen Module. Das ist eine erneute Prüfung durch den Lean-Kernel. Sie ersetzt weder eine unabhängige inhaltliche Begutachtung noch den vollständigen Build sämtlicher CNNA-Module.

**Numerische Kontrollen.** Das Prüfprogramm im Paket rechnet bei der diskreten Bewegung exakt in der Darstellung $(x,v\sqrt{1-c^2})$ mit rationalen $x,v,c$ und $c=2\lambda-1$. Es prüfte 8.640 Kombinationen aus Arität, Präparation, Zeit und Verzögerung sowie 1.536 Summen- und Flächentests. Die Resultate ersetzen keine Beweise.

Für das globale Beispiel wurde $u_n(t)=(n+1)J_{n+1}(2t)/t$ für $t>0$ verwendet. Dies ergibt sich aus der ungeraden Fortsetzung der Halbgeradenlösung oder durch Einsetzen der Bessel-Rekursion in die Nachbargleichung. Eine unabhängige dünn besetzte Matrixexponentialrechnung für $t=2,8,32$ stimmte innerhalb der programmierten Normtoleranz $5\cdot10^{-11}$ überein. Oberhalb von $2t+28t^{1/3}+60$ wurde die Reihe abgeschnitten. Die numerische Normabweichung wurde unter $2\cdot10^{-10}$ geprüft. Dies ist keine zertifizierte Intervallrechnung.

Für die harmonische Energie wurde die folgende endliche Auswertung mit geometrisch fortgesetzten Basisvektoren benutzt. Setze $c_q=q^{-1}\sum_{j<q}w_j$ und $v_n=\sum_{d\ge0}c_q^d u_{n+d}$. Auf den ausgewählten Generationen zieht die adjungierte Gleichverteilung eine Generation um den Faktor $c_q$ zurück. Die projizierten summenfreien Kinderzeilen haben für Generation null das Normquadrat 1, für $n\ge1$ jeweils $(\rho_q^2-qc_q^2)\rho_q^{2n-2}$. Die harmonisch fortgesetzten ausgeglichenen Einheitszeilen sind orthogonal und besitzen Normquadrat $1/\rho_q$. Mit der [Dichte der Blöcke](https://github.com/antaris82/CNNA-Research/blob/4d5c3f68c912aa726094521cb64f10abf39e5e00/PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockDensity.lean#L14) folgt

$$
\|P_{a,q}U(t)g\|^2
=\rho_q\left(|v_0|^2+(\rho_q^2-qc_q^2)\sum_{n\ge1}\rho_q^{2n-2}|v_n|^2\right).
$$

Für 60 endliche Testvektoren mit sechs Generationen und Breiten zwei bis sechs ergab der Vergleich mit explizit ausgeschriebenen Kantenzeilen eine maximale absolute Abweichung von $3{,}33\cdot10^{-16}$. Die Zahlen dienen der Kontrolle des analytischen Modells. Die Abschnitte 5.1–5.6 sind mathematische Herleitungen in einer klassischen Realisierung und keine neuen Lean-Sätze oder empirischen Befunde.
