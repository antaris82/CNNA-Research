# Welche Information trägt die Bewegung der Markierungen?

Paper H · CR-chatgpt-20b40093dcff4705ad7fac080905bf1d · isolierter Kandidat

**Eine einzelne Markierungsebene reicht auch im Grenzwert nicht aus. Eine endliche Überlagerung vieler Markierungsmoden kann dagegen einen Zustand so vorbereiten, dass der Fehler für alle positiven und negativen Zeitschritte klein bleibt.** Das trennt die Darstellbarkeit eines Zustands von der Erzeugung einer räumlichen Drehung.

## Von einer Ebene zu vielen Moden

Sei $x$ im festen harmonischen Sektor der beiden Ausgänge und $q$ die Zahl der Kinder im Sektor. Für jedes $y$, das auf den beiden Sternen einer einzelnen Markierung getragen ist, gilt

$$
\|x\|^2 \le (1+q^3)\|x-y\|^2 .
$$

Die Markierung darf mitwandern, beliebig breit werden und eigene Koeffizienten tragen. Die Abschätzung gilt auch für eine nachträglich normierte Projektion. Bei orthogonaler Projektion fehlen mindestens $1/(1+q^3)$ der ursprünglichen Norm im Quadrat. Bei $q=2$ sind das mindestens $1/9$. Die Schranke beansprucht keine Optimalität. Sie gilt bei festem Sektor und wird bei wachsendem $q$ schwach.

Auch eine beliebige Umkodierung in eine gemeinsame zweidimensionale Ebene pro Verfeinerung scheitert, wenn alle Paarungen erhalten bleiben sollen. Bereits drei aufeinanderfolgende Zustände eines einzigen Speicherstarts haben strikt positive Gram-Determinante. Die beiden transversalen Freiheitsgrade **pro Impuls** bleiben damit vereinbar.

Die Gegenkonstruktion benutzt die vorhandene Mode $B_e^{(m)}$ am Kind einer Kante $e$, mit $m$ ausgehenden Kanten im rechten Stern. Für den Kanten-Einheitsvektor $u_e$ gilt exakt

$$
\|u_e-B_e^{(m)}\|^2=\frac1{1+m}.
$$

Für jeden Zustand $x$ und jede Genauigkeit $2^{-k}$ gibt es eine endliche Kantenliste und eine gemeinsame Breite mit

$$
y=\sum_{e\in E_j}x_e B_e^{(m)},\qquad
\|F^{-b}F^a x-F^{-b}F^a y\|^2=\|x-y\|^2\le 2^{-k}
$$

für alle $a,b\ge 0$ und beide geprüften reversiblen Kontaktregeln $F$. Die Näherung wird einmal **vor** der Bewegung gewählt. Beide Zustände durchlaufen danach dieselbe vollständige Dynamik. Ein autonomer Algorithmus, der stets innerhalb endlich vieler Markierungsmoden bleibt, ist damit noch offen.

Für eine lineare Isometrie $H$ auf dem ganzen Energieraum gibt es jetzt ein vollständiges Kriterium. Es genügt, für alle Paare der verwendeten Markierungsmoden $B_i,B_j$ zu zeigen

$$
\langle HF B_i,B_j\rangle=\langle FH B_i,B_j\rangle.
$$

Genau dann kommutiert $H$ mit beiden Zeitrichtungen. Der Beweis benutzt die Dichte zweimal. Eine nur auf ihrer lokalen Ebene bestimmte Holonomie liefert noch kein solches $H$. Endliche Kontaktblöcke mit beliebigen Ankerwechseln können auf markierten Endpunkten nur einen Fixpunkt erreichen. Das gilt auch für starke Grenzwerte mit beliebig späten Blöcken gemeinsam beschränkter Ankerbreite.

## Drehsinn und Lichtkegel

Im expliziten Vergleich werden eine echte markierte Schleife und eine gewählte Zuordnung zwischen Markierung und beiden Ausgängen benutzt. Für das unskalierte zirkulare Paket $x$ der Länge $N\ge 1$ hat jeder Puls Normquadrat zwei. Die Zeitphase $z$ und der übertragene Drehparameter $w$ liegen auf dem Einheitskreis. Für die beiden Charaktere gilt $w_+=w$, $w_-=\bar w$. Vergleiche $x$ mit dem um einen Schritt verschobenen, gedrehten Paket $y=F(w_\pm x)$. Dann

$$
E_\mathrm{s}=\|(x+y)/2\|^2,\quad E_\mathrm{d}=\|(x-y)/2\|^2,
$$
$$
E_\mathrm{s}+E_\mathrm{d}=2N,\qquad
E_\mathrm{s}-E_\mathrm{d}=2(N-1)\operatorname{Re}(w_\pm z).
$$

Die Differenz der beiden Kontraste ist $-4(N-1)\operatorname{Im}(w)\operatorname{Im}(z)$. Bei $N=1$ oder reeller Zeitphase verschwindet sie. Bei nichtreeller Zeitphase und $N\ge2$ unterscheidet schon das im Bestand konstruierte Paar markierter Schleifen die Charaktere als Paar von Messwerten. Spiegelung der Zuordnung oder Umkehr der Zeitphase vertauscht die Ergebnisse. Das Aufteilen und Zusammenführen der Amplituden ist ein mathematischer Vergleich. Die Ausführung durch einen nativen Detektor ist offen.

**Gegenprobe am Lichtkegel.** Führt man die Bezugsrahmen mit, liefert der vorhandene Lorentztransport zwischen beliebigen zwei zukunftsgerichteten Nullvektoren für dieselben Parameter dieselbe Familie von Kontrasten. Sogar bei fester Strahlrichtung scheitert jede Funktion, die allein daraus die Zeitkomponente für alle zulässigen Rahmen rekonstruieren soll. Der Vergleich variiert die Rahmen und den dazu passend konstruierten Transport. Er bindet $z$ an keine physikalische Frequenz. Eine zusätzliche, dynamisch hergeleitete Bindung zwischen Phase und Viererimpuls könnte die Mehrdeutigkeit aufheben.

## Was kann eine frühe Auslese belegen?

Das Ergebnis hängt vom zugelassenen Präparationsraum ab.

- Im bekannten zweidimensionalen Anfangsraum bestimmt das erste vollständige Ausgangsamplitudenpaar den Anfangszustand.
- In der gemeinsamen abgeschlossenen Bahnhülle darf ein später auftauchender Puls verborgen sein. Für jeden Standardstart, jede endliche Zahl $m$ an Runden und $r=\mathrm{cl104A}(b)^2$ hat die Menge der verträglichen Einheitszustände exakt den quadrierten Durchmesser $4r^{2m}$. Bekannt sind die vollständigen Amplituden bis einschließlich Runde $m$ an allen Verzögerungen. Selbst alle späteren Einzelkanalintensitäten des Standardstarts verkleinern diesen Durchmesser nicht. Ein Spiegelzustand kehrt sämtliche späteren Pulsvorzeichen um. Bei $m=0$ ist das ein globaler Vorzeichenwechsel. Für wachsendes $m$ konvergiert der Durchmesser gegen null.
- Zwei weitere Einheitszustände können einen gemeinsamen positiven Vorpuls zeigen und erst anschließend entgegengesetzt zirkulare Einzelpulse liefern. Jede punktweise reelle Analysatorzeile liefert zu allen Zeiten die gleiche Intensität. Ein komplexer Analysator kann sie trennen.
- Für mehrpulsige zirkulare Pakete liefert eine reelle Zeile $u$ am aktuellen und $v$ am vorherigen Puls einen Intensitätsunterschied genau bei $\operatorname{Im}(z)\det(u,v)\ne0$. Drei reelle Amplitudenpaare genügen für einen Test ohne vorgegebene Phase. Bereits die orientierte Fläche aus älterem und jüngerem reellen Paar beträgt bei der hier verwendeten halben Amplitude $\pm\operatorname{Im}(z)/4$. Einzelpuls und mehrpulsiges Paket sind verschiedene Präparationen.

Ein früher positiver Eintrag kann also je nach Quellenmodell verschieden viel belegen. In keinem dieser Tests ist die Teilchenzahl definiert. Ein nutzbares Elektron nach einer vorbereitenden Messung verlangt einen gesonderten Nachweis der Präparation und ihres Fortbestands.

[Beweiswege, Gegenproben, Primärquellen und offene Aufgaben](REPORT.md) · [Lean-Protokoll](build.log) · [Axiome](axioms.log) · [rationale Kontrollen](controls.log)
